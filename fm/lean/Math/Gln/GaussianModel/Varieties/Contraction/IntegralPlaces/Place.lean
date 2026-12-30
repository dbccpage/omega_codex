import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.CompleteRing
import Gln.GaussianModel.Varieties.Transfer.PascalLines

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Integral
open GaussianFoundations GaussianFoundations.Laurent Filter Setting Ground Matrix RamanujanBound Topology GaussianCohomology MulOpposite
open GaussianCohomology.Angles.Exact (halves)
open Jets (rlen)
variable [Ground] {v : L.Place} {D : ℕ} {t : ℝ} {α β N : Type} [Fintype α] [Fintype β] [Ring N] [Norm N] [Neumann N]

def up : (integralOperators₂ v)ᵐᵒᵖ →ₐ[Qbar] Ops := ⟨(integralOperators₂ v).subtype.op, fun _ => rfl⟩

theorem up_copy (e) (x : (integralOperators₂ v)ᵐᵒᵖ) : up ((copy e).op x) = copyAlong e (up x) := by
  obtain ⟨S, c, l⟩ := Laurent.exists_lies (up x, x.unop.1)
  obtain ⟨g, h⟩ := Site.exists_extend c e.injective.injOn
  rw [copyAlong_eq (lies_prod.1 l).1 h]; exact congrArg op (copyAlong_eq (lies_prod.1 l).2 h)

def mirrored {S N : Type} [Ring S] [Ring N] (φ : Sᵐᵒᵖ →+* N) : S →+* Nᵐᵒᵖ := (RingHom.op φ).comp (RingEquiv.opOp S).toRingHom

theorem norm_le_up (φ : (integralOperators₂ v)ᵐᵒᵖ →+* N) (x) : ‖φ x‖ ≤ ‖up x‖ := (norm_le (mirrored φ) x.unop :)

omit [Ground] in
theorem mrank_unop {S : Type} [Ring S] (φ : Sᵐᵒᵖ →+* N) (m : Matrix α β Sᵐᵒᵖ) : mrank (m.map φ) = mrank ((mᵀ.map unop).map (mirrored φ)) := by rw [Transfer.mrank_op]; rfl

theorem mrank_le_up (φ : (integralOperators₂ v)ᵐᵒᵖ →+* N) (m : Matrix α β (integralOperators₂ v)ᵐᵒᵖ) : mrank (m.map φ) ≤ mrank (m.map up) := by
  grw [mrank_unop, Integral.mrank_le, ← mrank_map _ (mirrored (S := Op L) (N := Ops) (.id _))]; exact (mrank_unop (up (v := v)).toRingHom m).ge

def coefSites : Site ↪ Site := .trans (.trans .inr halves.toEmbedding) (.trans .inr sites.toEmbedding)
def oddSites : Site ↪ Site := halves.symm.toEmbedding.trans (.trans (.sumMap (.refl _) (.trans .inl halves.toEmbedding)) halves.toEmbedding)

theorem exists_kernel_deep (v : L.Place) (p : 0 < t) : ∃ (N : NeumannAlg ℚ) (φ : integralOperators₂ v →+* N), ∀ x, IsDeep t x ↔ φ x = 0 :=
  let ⟨N, φ, h, _⟩ := exists_depth v p; ⟨N, φ, fun x => by rw [← Neumann.eq_zero_iff, h, div_eq_zero_iff, or_iff_left p.ne', IsDeep]⟩

namespace Root
variable (ρ : Root D v)

def ideal (t : ℝ) (p : 0 < t := by positivity) : TwoSidedIdeal ρ.O := by
  refine .mk' {a | ∃ x, IsDeep t x ∧ Hat.of ρ.π ^ 1 ∣ a - Hat.of x} ?_ (fun ⟨x, a, b⟩ ⟨y, c, d⟩ => ?_) (fun ⟨x, a, b⟩ => ?_) (fun {c _} ⟨x, a, b⟩ => ?_) fun {_ c} ⟨x, a, b⟩ => ?_
  all_goals obtain ⟨N, φ, h⟩ := exists_kernel_deep v p
  · exact ⟨0, by simp [h]⟩
  · exact ⟨x + y, by simp_all only [map_add, add_zero], by rw [map_add, add_sub_add_comm]; exact b.add d⟩
  · exact ⟨-x, by simpa [h] using a, by rwa [map_neg, neg_sub_neg, dvd_sub_comm]⟩
  · exact let ⟨y, d⟩ := c.exists_dvd 1; ⟨y * x, by simp [h, (h x).1 a], by rw [map_mul]; exact dvd_mul_sub Hat.comm d b⟩
  · exact let ⟨y, d⟩ := c.exists_dvd 1; ⟨x * y, by simp [h, (h x).1 a], by rw [map_mul]; exact dvd_mul_sub Hat.comm b d⟩

theorem mem_ideal {p a} : a ∈ (ρ.ideal t p).asIdeal ↔ ∃ x, IsDeep t x ∧ Hat.of ρ.π ∣ a - Hat.of x := by simp [ideal]

theorem π_mem (p : 0 < t) : Hat.of ρ.π ∈ (ρ.ideal t).asIdeal := let ⟨_, _, h⟩ := exists_kernel_deep v p; ρ.mem_ideal.2 ⟨0, by simp [h]⟩

theorem pow_le (p : 0 < t) : ∃ j, (ρ.ideal (t + t)).asIdeal ^ j ≤ .span {Hat.of ρ.π} := by
  have key (j : ℕ) : (ρ.ideal (t + t)).asIdeal ^ (j + 1) ≤ (ρ.ideal ((j + 1) * t + t / 2)).asIdeal := by
    induction j with
    | zero => rw [Submodule.pow_one]; exact fun _ m => ρ.mem_ideal.2 ((ρ.mem_ideal.1 m).imp fun _ => .imp_left (·.mono (by simp [p.le])))
    | succ j ih =>
      refine (Submodule.pow_succ _).trans_le (Ideal.mul_le.2 fun a m b n => ?_)
      obtain ⟨⟨x, h, c⟩, y, k, d⟩ := And.intro (ρ.mem_ideal.1 (ih m)) (ρ.mem_ideal.1 n)
      exact ρ.mem_ideal.2 ⟨x * y, (h.mul (t := t + t / 2) (k.mono (by linarith)) (by positivity) (by positivity) (half_pos p)).mono (by push_cast; linarith),
        by simpa using dvd_mul_sub (n := 1) Hat.comm (by simpa using c) (by simpa using d)⟩
  obtain ⟨c, c0, l⟩ := ρ.finite
  obtain ⟨j, h⟩ := exists_lt_nsmul p c
  refine ⟨_, (key j).trans fun a m => ?_⟩
  obtain ⟨x, k, d⟩ := ρ.mem_ideal.1 m
  obtain ⟨y, e⟩ := (dvd_sub_left (map_dvd Hat.of (ρ.dvd c0 l (k.tail c0 (by rw [nsmul_eq_mul] at h; linarith))))).1 d
  exact Ideal.mem_span_singleton'.2 ⟨y, (e.trans (Hat.comm y)).symm⟩

variable (A : Type) [CommRing A] [IsLocalization.Away (D : ℤ) A] [Algebra A Qbar]

abbrev place (q : ℕ+) (conj : Qbar ≃+* Qbar) : Contract.Place A where
  toLocal := ρ.toLocal A
  N := τ.N
  pos := τ.N_pos
  dvd m p := Ground.dvd ⟨m, p⟩
  q := q
  conj := conj
  π := Hat.of ρ.π
  π_comm := Hat.comm
  spare_π := by simp
  shift_π := by rintro _ ⟨W, rfl⟩; simp
  thin n := (ρ.ideal (1 / (n + 1) + 1 / (n + 1))).asIdeal
  π_mem _ := ρ.π_mem _
  pow_le _ := ρ.pow_le (by positivity)
  exists_rank m := by
    choose m₀ c e using fun p q => (m p q).exists_dvd 1
    have lim : Tendsto (fun n : ℕ => (1 / (n + 1) + 1 / (n + 1) : ℝ)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨add_zero (0 : ℝ) ▸ tendsto_one_div_add_atTop_nhds_zero_nat.add tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Set.mem_Ioi.2 (by positivity)⟩
    refine (Integral.exists_rank (of m₀)).imp fun r h ε pos => (lim.eventually (h ε pos)).mono fun n h Λ _ _ Q fin z => ?_
    have kill (x) (d) : Q.op (Hat.of x) = 0 := z _ (ρ.mem_ideal.2 ⟨x, d, by simp⟩)
    have π := z _ (ρ.π_mem _)
    obtain o | p := eq_or_ne (moduleLength Λ Q) 0
    · have : moduleLength Λ (Q.matrix m).range = 0 := nonpos_iff_eq_zero.1 ((moduleLength_submodule_le _).trans ((moduleLength_pi_le ..).trans (ENNReal.tsum_eq_zero.2 fun _ => o).le))
      simp only [rlen]; erw [this, o]; simp
    obtain ⟨N, φ, k⟩ := Transfer.exists_rank_module (ENNReal.toReal_pos p fin) (Q.op.comp (Hat.of (k := Qbar) (π := ρ.π)).toRingHom)
    rw [show rlen Λ (Q.matrix m).range = _ from .trans (congrArg (fun f : _ →ₗ[Λ] _ => rlen Λ f.range) (by simp [Contract.Local.Value.matrix, eq_add_of_sub_eq (e _ _), π])) (k (of m₀)), mul_comm, ← sub_mul, abs_mul]
    refine mul_le_mul (h φ fun x d => ?_) (abs_of_nonneg ENNReal.toReal_nonneg).le (abs_nonneg _) pos.le
    have := k (of fun _ _ : Unit => x)
    rw [LinearMap.range_eq_bot.2 (by ext; simp [kill x d])] at this
    simpa [mrank_unique, rlen, ENNReal.toReal_eq_zero_iff, p, fin, Neumann.eq_zero_iff] using this
  odd := ρ.move (.refl _) oddSites
  odd_auxiliary_eq x := (ρ.move_move ..).trans (by congr 2; ext; simp [oddSites])
  odd_shift := by rintro _ ⟨W, rfl⟩ x; simp only [move_move]; congr 2
  mat_const a := RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (D : ℤ)) (j := (@Contract.Local.mat _ _ (ρ.toLocal A) .one ⟨(ρ.toLocal A).one_mem⟩).comp (algebraMap A _))
    (k := (algebraMap Qbar ρ.O).comp (algebraMap A Qbar)) (Subsingleton.elim ..)) a

theorem commute_move {e : Site ↪ Site} {f g} (d : Disjoint (Set.range e) (.range (onSites f g))) (x y) : Commute (Hat.of (copy e x)) (ρ.move f g y) :=
  Hat.hom_ext (a := Hat.of (copy e x)) (f := ρ.move f g) (g := ρ.move f g) (by simp) (by simp) (fun y => Commute.map (Subtype.ext (Marked.commute_copies d x.1 y.1) : Commute (copy e x) (copy _ y)) Hat.of) y

theorem copy_trans (e f) (x : integralOperators₂ v) : copy f (copy e x) = copy (e.trans f) x := Subtype.ext (copy_copy e f x.1)

theorem shift_coef (f) (x : integralOperators₂ v) : copy (onSites f (.refl _)) (copy coefSites x) = copy coefSites x := (copy_trans ..).trans (by congr 2; ext; simp [coefSites])

def coef : (integralOperators₂ v)ᵐᵒᵖ →ₐ[Qbar] (ρ.toLocal A).Coef := AlgHom.op <| (Hat.of.comp (copy coefSites)).codRestrict _ fun x =>
  ⟨by rintro _ ⟨y, rfl⟩; exact (ρ.commute_move (Set.disjoint_range_iff.2 fun _ => sites.surjective.forall.2 (by simp [coefSites])) x y).symm,
    Algebra.mem_iInf.2 fun _ => Algebra.mem_iInf.2 (by rintro ⟨W, rfl⟩; exact congrArg Hat.of (shift_coef _ x))⟩

end Root
end GaussianVarieties.Integral
