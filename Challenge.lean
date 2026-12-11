import Module.Proof

namespace SheafControl

/-- The overlap-credit inequality for compatible safe local sections. -/
theorem challenge
    (S : TwoRegionSheaf) (E : EntropyModel S) (B : LocalBarrier S E)
    (l : S.Left) (r : S.Right)
    (hcompat : S.leftOverlap l = S.rightOverlap r)
    (hl : B.leftSafe l) (hr : B.rightSafe r)
    (k : Nat) (hk : k ≤ E.overlapEntropy (S.leftOverlap l)) :
    ∃ g : S.Global,
      S.restrictLeft g = l ∧ S.restrictRight g = r ∧
      E.globalEntropy g ≤ B.leftBudget + B.rightBudget - k := by
  exact entropy_with_overlap_credit S E B l r hcompat hl hr k hk

#print axioms safe_gluing_entropy_bound
#print axioms entropy_with_overlap_credit
#print axioms challenge

end SheafControl