import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.Bound.Estimate

namespace SteinbergRankThree.Picard.Cox
open Filter Finset MvPolynomial Local.Bound

theorem IsTop.isLocal {Λ S : Type} [AddCommMonoid Λ] [CommRing S] {C : Cox Λ S} {χ} (h : C.IsTop χ) : C.IsLocal χ := by
  let I : Ideal (MvPolynomial Λ ℝ) := .span {r | ∃ μ ν, X (μ + ν) - X μ - X ν = r}
  let π := Ideal.Quotient.mkₐ ℝ I
  have add μ ν : π (X (μ + ν)) = π (X μ) + π (X ν) := by
    rw [← map_add]; exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨μ, ν, sub_sub ..⟩)
  have same {f g} (e : π f = π g) : χ f = χ g := by
    suffices ∀ f ∈ I, ∀ r, χ (f * r) = 0 by simpa [sub_eq_zero] using this _ (Ideal.Quotient.eq.1 e) 1
    intro f m
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨μ, ν, rfl⟩ := m; simp [sub_mul, h.add]
    | zero => simp
    | add f g _ _ a b => simp [add_mul, a, b]
    | smul c f _ a => intro r; rw [smul_eq_mul, mul_comm c, mul_assoc, a]
  have onto f : ∃ g : MvPolynomial C.Net ℝ, π (rename Net.line g) = π f := by
    obtain ⟨ν, net⟩ := C.exists_net
    choose n x net using net
    refine ⟨aeval (fun μ => X ⟨_, _, _, net μ⟩ - X ⟨_, _, _, net 0⟩) f, ?_⟩
    induction f using MvPolynomial.induction_on <;> simp_all [-aeval_eq_bind₁]
  choose lift e using onto
  obtain ⟨N, high, span⟩ := h.out
  intro T
  let G := T.biUnion fun t => (lift t).vars
  obtain ⟨w, mem, undo⟩ := exists_untwist (τ := first G) (F := G) N fun j n => ite_eq_right n
  obtain ⟨K, hK⟩ := bounded_of_mem (T := T) (t := (w * lift ·)) (G := G)
    (fun t m => (vars_mul ..).trans (union_subset (mem_supported.1 mem) (subset_biUnion_of_mem (fun t => (lift t).vars) m))) span
  refine ⟨K, fun r near => ?_⟩
  replace near : Near T (w * lift ·) (w * lift r) := fun p => (near p).imp fun J ⟨z, c, b, m⟩ => ⟨z, c, b, by
    refine (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ (rename Net.line w) m)).1 (Ideal.span_mono Set.subset_union_left (Ideal.Quotient.eq.1 ?_))
    change π _ = π _
    simp [e, mul_sub, mul_sum]⟩
  obtain ⟨F, ⟨p, agree, le⟩, big : _ ⊆ F⟩ := ((hK _ near).and (eventually_ge_atTop (lift r).vars)).exists
  let ψ := χ ∘ₗ (rename fun j : F => j.1.line).toLinearMap
  have pow (a : F → ℕ) (k : ℕ) : ψ ((∑ j, (a j : ℝ) • X j) ^ k) = χ (X (∑ j, a j • j.1.line) ^ k) := same <| by
    let φ := AddMonoidHom.mk' (fun μ => π (X μ)) add
    simp [show ∀ μ, π (X μ) = φ μ from fun _ => rfl, Nat.cast_smul_eq_nsmul]
  obtain ⟨q, deg, jet, ev⟩ := exists_jet_eq ψ fun a k l => (pow a k).trans (high _ k l)
  obtain rfl : p = q := ext_nat fun a => by simp only [← agree a, ev, pow]
  obtain ⟨g, hg⟩ := exists_rename_eq_of_vars_subset_range (lift r) ((↑) : F → _) Subtype.val_injective (by simpa using big)
  rw [undo _ _ ((totalDegree_rename_le ..).trans deg), ← hg, jet_rename Subtype.val_injective, jet] at le
  rwa [← same (e r), ← hg, rename_rename]

end SteinbergRankThree.Picard.Cox
