import OptimalOTS.Dag

/-!
# OptimalOTS declared widths price the verifier and bound the actual signature

Pool candidate BY2-3. The credited total-length frontier states its
limitations verbatim: it "does not prove unforgeability, disclosure
capacity, reconstruction cost, or node pricing, and total length here
is the sum of declared node widths, not a signature-size bound".

This bundle converts declared widths into the deployed quantities for
every `OptimalOTS.Dag.Scheme` and cut: the encoded disclosure payload
has length exactly `revealBits`, nonce plus payload is at most
`maxSignatureBits = 5504` (payload at most 5376), every disclosed node
fits inside the payload at its offset, the root is undisclosed and
256 bits, the index query prices at one compression, reconstruction
pricing is bounded by keygen pricing and the `2^20` keygen budget, and
every node's price is at most `1 + totalWidths / 512`, so keygen
pricing is at most `size * (1 + totalWidths / 512)` in declared widths.

Consumer: OptimalOTS / leanSPHINCS one-time-signature deployment
sizing and verifier-cost budgeting from a graph's declared widths.

Prior art: merged #2747 total-length frontier (declared widths, no
pricing/size conversion), merged #2967 signature-size frontier,
closed #4046 verifier-cost floor, open #2810 block-cost pricing,
merged #5300 disclosure capacity. None states this joint
encode-length + offset-fit + width-priced keygen/reconstruction
bundle over an arbitrary scheme and cut.
-/

namespace Contribution

open OptimalOTS OptimalOTS.Dag

theorem blockCost_le (k : ℕ) : blockCost k ≤ 1 + k / 512 := by
  unfold blockCost blockBits
  omega

theorem encode_length (G : Graph) (A : Finset (Fin G.size))
    (x : G.Assignment) : (G.encode A x).length = G.revealBits A := by
  unfold Graph.encode Graph.revealBits
  rw [List.length_flatMap]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ A <;> simp [hv, toBits]

theorem result :
    ∀ (S : Scheme) (i : Fin numCuts) (x : S.graph.Assignment),
      (S.graph.encode (S.sets i) x).length = S.graph.revealBits (S.sets i) ∧
      nonceBits + (S.graph.encode (S.sets i) x).length ≤ maxSignatureBits ∧
      S.graph.revealBits (S.sets i) ≤ 5376 ∧
      S.graph.root ∉ S.sets i ∧
      S.graph.len S.graph.root = 256 ∧
      S.verifyCost i = 1 + S.graph.reconstructCost (S.sets i) ∧
      S.graph.reconstructCost (S.sets i) ≤ S.graph.keygenCost ∧
      S.graph.keygenCost ≤ 2 ^ 20 ∧
      S.verifyCost i ≤ 1 + 2 ^ 20 ∧
      (∀ v : Fin S.graph.size,
        S.graph.nodeCost v ≤ 1 + (∑ w, S.graph.len w) / 512) ∧
      S.graph.keygenCost ≤
        S.graph.size * (1 + (∑ w, S.graph.len w) / 512) ∧
      (∀ v ∈ S.sets i,
        S.graph.offset (S.sets i) v + S.graph.len v ≤
          S.graph.revealBits (S.sets i)) := by
  intro S i x
  have henc := encode_length S.graph (S.sets i) x
  have hreveal := S.reveal_le i
  have hnode : ∀ v : Fin S.graph.size,
      S.graph.nodeCost v ≤ 1 + (∑ w, S.graph.len w) / 512 := by
    intro v
    unfold Graph.nodeCost
    cases hk : S.graph.kind v with
    | source => simp
    | det ps hlt f hloc => simp
    | hash p hlt hlen =>
      simp only []
      refine le_trans (blockCost_le _) ?_
      have hp : S.graph.len p ≤ ∑ w, S.graph.len w :=
        Finset.single_le_sum (fun w _ => Nat.zero_le _) (Finset.mem_univ p)
      omega
  have hrecon : S.graph.reconstructCost (S.sets i) ≤ S.graph.keygenCost := by
    unfold Graph.reconstructCost Graph.keygenCost
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun v _ _ => Nat.zero_le _)
  have hidx : idxCost = 1 := by
    unfold idxCost blockCost blockBits msgBits nonceBits
    decide
  have hrootlen : S.graph.len S.graph.root = 256 := by
    have h := S.graph.root_isHash
    unfold NodeKind.IsHash at h
    cases hk : S.graph.kind S.graph.root with
    | source => rw [hk] at h; exact absurd h (by simp [NodeKind.IsHash])
    | det ps hlt f hloc => rw [hk] at h; exact absurd h (by simp [NodeKind.IsHash])
    | hash p hlt hlen => rw [hlen]; rfl
  refine ⟨henc, ?_, ?_, S.root_not_mem i, hrootlen, ?_, hrecon,
    S.keygen_le, ?_, hnode, ?_, ?_⟩
  · rw [henc]; omega
  · unfold nonceBits maxSignatureBits at hreveal; omega
  · unfold Scheme.verifyCost; rw [hidx]
  · unfold Scheme.verifyCost; rw [hidx]
    have := S.keygen_le; omega
  · unfold Graph.keygenCost
    calc ∑ v, S.graph.nodeCost v
        ≤ ∑ _v : Fin S.graph.size, (1 + (∑ w, S.graph.len w) / 512) :=
          Finset.sum_le_sum fun v _ => hnode v
      _ = S.graph.size * (1 + (∑ w, S.graph.len w) / 512) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro v hv
    unfold Graph.offset Graph.revealBits
    have hsub : (S.sets i).filter (· < v) ∪ {v} ⊆ S.sets i := by
      intro w hw
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hw
      rcases hw with ⟨h, -⟩ | rfl
      · exact h
      · exact hv
    have hdisj : Disjoint ((S.sets i).filter (· < v)) {v} := by
      rw [Finset.disjoint_singleton_right]
      simp
    calc (∑ w ∈ (S.sets i).filter (· < v), S.graph.len w) + S.graph.len v
        = ∑ w ∈ (S.sets i).filter (· < v) ∪ {v}, S.graph.len w := by
          rw [Finset.sum_union hdisj, Finset.sum_singleton]
      _ ≤ ∑ w ∈ S.sets i, S.graph.len w :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun w _ _ => Nat.zero_le _)

end Contribution

#print axioms Contribution.result
