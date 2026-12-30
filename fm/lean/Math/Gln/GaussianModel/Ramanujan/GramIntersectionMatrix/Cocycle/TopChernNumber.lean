import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Cocycle.ChernClasses
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.Zeros

noncomputable section
namespace RamanujanBound.Variety.Placing
open Matrix Function Chern PowerSeries
variable {k Φ ι : Type} [Field k] [Fintype ι] {X : Variety k} [X.Projective] {R : Subalgebra k (Φ → k)} {U : X.Placing R}
  {ρ : Φ → Φ → Matrix ι ι k} {w : Φ} {σ : Φ → Φ} {v : Φ → ι → k}

theorem nakayama {x : X.Point} {J : Ideal X.A} (h : ∀ s : X.Form, s.val ∈ x.ideal → ∃ b ∉ x.ideal, b * s.val ∈ J ⊔ x.ideal * x.ideal)
    {a} (m : a ∈ x.ideal) : ∃ b ∉ x.ideal, b * a ∈ J := by
  have iff := IsLocalization.algebraMap_mem_map_algebraMap_iff x.ideal.primeCompl x.Ring
  refine (iff J a).1 (Submodule.le_of_le_smul_of_le_jacobson_bot (I := x.ideal.map (algebraMap _ x.Ring)) (IsNoetherian.noetherian _) ?_ ?_ (Ideal.mem_map_of_mem _ m))
  · exact Localization.AtPrime.map_eq_maximalIdeal.trans_le (IsLocalRing.maximalIdeal_le_jacobson _)
  · rw [smul_eq_mul, ← Ideal.map_mul, ← Ideal.map_sup, Ideal.map_le_iff_le_comap]
    exact le_of_forms fun s m => (iff _ _).2 (h s m)

def Slice.ideal (S : U.Slice w σ) (K : Ideal X.A) : Ideal R where
  carrier := {φ | U.Ratio w K 0 fun w => φ.1 (σ w)}
  zero_mem' := Ratio.zero
  add_mem' := Ratio.add
  smul_mem' φ _ h := (S.ratio φ.2).smul h

variable (R) in
def Cuts (v : Φ → ι → k) (w : Φ) (S : Φ → Prop) : Prop :=
  ∀ J : Ideal R, (∀ i (φ : R), φ.1 = (v · i) → φ ∈ J) → (∀ φ : R, φ.1 w = 0 → φ * φ ∈ J) → ∀ φ : R, (∀ w', S w' → φ.1 w' = 0) → φ ∈ J

variable {p : ℕ} [CharP k p] [Fact p.Prime] [sm : (plain X).Smooth] [X.Integral] [IsAlgClosed k] [cov : U.Covers] {c : (BundleGrothendieckRing X)⟦X⟧}

theorem HasChern.integral_eq (h : U.HasChern ρ c) (dim : Fintype.card ι = X.dim) (hv : U.IsVector ρ 0 v)
    (simple : ∀ w, v w = 0 → Cuts R v w (U.pt w = U.pt ·)) : integral (coeff X.dim c) = (U.pt '' {w | v w = 0}).ncard := by
  classical
  obtain ⟨E, C, _, faith, t, ht, val⟩ : ∃ (E : X.Mod) (C : U.Coords ρ E), Module.Finite X.A E ∧ C.Faithful ∧ ∃ t ∈ E.deg 0, ∀ w, C.coord w t = v w := by
    obtain ⟨E, C, b, -⟩ := h
    have := b.finite
    let D := C.extend (F := X.O) (fun w => (LinearMap.toSpanSingleton k _ (v w)).comp (U.val w : X.A →+* k).toSemilinearMap) fun d => by simpa using hv.smul d
    exact ⟨_, D.quot, inferInstance, D.faithful_quot, _, ⟨(0, 1), ⟨(E.deg 0).zero_mem, X.one_mem⟩, rfl⟩, fun w =>
      show C.coord w 0 + U.val w 1 • v w = _ by simp⟩
  have b := faith.bundle
  obtain rfl := h.unique ⟨E, C, b, rfl⟩
  rw [dim] at b
  let u : E.dual ⟶ X.O := ⟨LinearMap.applyₗ t, fun h => by simpa using h _ _ ht⟩
  have ratio {w σ} (S : U.Slice w σ) (i) : U.Ratio w u.hom.range 0 fun w => v (σ w) i := by
    obtain ⟨s, n, ⟨F⟩⟩ := b.flat.exists_frame (x := U.pt w) trivial
    rw [U.mem_pt, ← S.self] at n
    have r := S.ratio (U.regular s.val)
    refine ((r.inv n).smul (Ratio.sum (g := 0) (fun j => (S.ratio ((C.vector (F.vec_mem j)).regular i)).smul
      ((S.ratio_iff (F.coord_mem j _ _ ht)).2 (.val (F.coord_mem j _ _ ht) (u.hom.mem_range_self (F.coord j))))) .univ)).congr ((r.ne n).mono fun w n => ?_)
    rw [inv_mul_eq_iff_eq_mul₀ n]
    simpa [val, mul_comm] using congr(C.coord (σ w) $(F.sum_coord t) i)
  have zeros (w) : U.pt w ∈ X.zeros u.hom.range ↔ v w = 0 := by
    refine ⟨fun z => funext fun i => ?_, ?_⟩
    · obtain ⟨σ, S⟩ := U.exists_slice w
      obtain ⟨s, n, f, d, m, e⟩ := ratio S i
      simpa [e, n, S.self] using (mem_iff d).1 (z m)
    · rintro z _ ⟨φ : E →ₗ[X.A] X.A, rfl⟩
      choose d e hd one using fun i => C.exists_homog w ((1 : Matrix ι ι k) i)
      obtain ⟨s, a, n, ha, -, m, q⟩ := C.exists_sum hd one hv
      refine ((U.pt w).isPrime.mem_or_mem (show s.val • φ t ∈ _ from ?_)).resolve_left (mt (U.mem_pt w s).1 n)
      rw [← map_smul, ← faith m (E.smul_mem s.mem ht) fun w => (q w).trans (by simp [val]), map_sum]
      exact Ideal.sum_mem _ fun i _ => φ.map_smul .. ▸ Ideal.mul_mem_right _ _ ((ha i).2 congr($z i))
  have key {w} (z : v w = 0) {a} : a ∈ (U.pt w).ideal → ∃ b ∉ (U.pt w).ideal, b * a ∈ u.hom.range := nakayama fun s m => by
    obtain ⟨σ, S⟩ := U.exists_slice w
    refine Ratio.mem s.mem ((S.ratio_iff s.mem).1 (simple w z (S.ideal _) ?_ (fun φ z => ?_) ⟨_, U.regular s.val⟩ fun w' e => ?_))
    · rintro i ⟨φ, _⟩ rfl
      exact (ratio S i).mono le_sup_left
    · have r := (S.ratio φ.2).of_zero (by rwa [S.self])
      have := (r.mul r).mono (le_sup_right (a := u.hom.range))
      rwa [add_zero] at this
    · simpa [U.val_scale s e] using (U.mem_pt w s).1 m
  have eq : X.zeros u.hom.range = U.pt '' {w | v w = 0} := by
    refine subset_antisymm (fun x z => ?_) (Set.image_subset_iff.2 fun w => (zeros w).2)
    obtain ⟨w, l⟩ := U.exists_le x
    have z' := (zeros w).1 (mem_zeros_of_le z l)
    exact ⟨w, z', l.antisymm' fun a m => let ⟨b, n, m⟩ := key z' m; (x.isPrime.mem_or_mem (z m)).resolve_left (mt (@l b) n)⟩
  rw [← eq, ← Int.cast_natCast, ← BundleOfRank.eulerClass_eq_ncard (E := E.dual) b.dual sm.out u (by rw [eq]; rintro _ ⟨w, z, rfl⟩ _; exact key z) 0,
    euler_eq_integral (E := E.dual) b.dual le_rfl, total_dual b.1, coeff_rescale]
  rcases X.dim.even_or_odd with e | e <;> simp [e.neg_one_pow]
end RamanujanBound.Variety.Placing
