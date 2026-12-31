import Gln.GaussianModel.Varieties.Relation.DifferentialOperator
import Gln.GaussianModel.Varieties.Relation.Square

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked TensorProduct Blocks
variable {S : Blocks} {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α]

namespace Omega
variable {n : ℕ} {δ η c : ℝ} {m : S.Mark} {z : S.Ring ⊗[Qbar] S.Ring}

def linear (D : Jets.FirstVariableOperator (S.var Qbar)) : S.Ring ⊗[Qbar] S.Ring →ₗ[Qbar] S.Ring := ⟨⟨D.hom, D.hom.map_add⟩, fun c z =>
  (congrArg D.hom (show c • z = 1 ⊗ₜ algebraMap _ S.Ring c * z by rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply'])).trans ((D.map_mul ..).trans (Algebra.smul_def ..).symm)⟩

theorem linear_mul (D) (z) (a b : S.Ring) : linear D (z * a ⊗ₜ b) = b * linear D (z * a ⊗ₜ 1) :=
  .trans (congrArg D.hom (show z * a ⊗ₜ b = 1 ⊗ₜ b * (z * a ⊗ₜ 1) by simp [mul_left_comm _ z])) (D.map_mul ..)

theorem slice_baseChange {M N : Type} [AddCommGroup M] [Module Qbar M] [AddCommGroup N] [Module Qbar N] (f : M →ₗ[Qbar] N) (l v) : slice l (f.baseChange R v) = f (slice l v) := by
  induction v <;> simp [*]

variable (S) in
def poles : ℕ := (Jets.exists_coefficients (S.var Qbar)).choose

theorem exists_taylor (pos : 0 < n) (d : δ ∈ Set.Ioc 0 1) : letI z := size S pos d; letI s (k) : ℤ := poles S * (z.t k - 1 : ℕ)
    ∃ (D : Fin z.rank → _) (ζ : Fin z.rank → _), (∀ p i, (D p).Kills (Jets.affine (S.embedded Qbar) i ^ z.t i)) ∧
      (∀ p g h, ∀ f ∈ Submodule.map₂ (TensorProduct.mk ..) (S.sections g) (S.sections h), linear (D p) f ∈ S.sections (g + h + s)) ∧
      (∀ g ≥ S.degree n S.room, ∀ h ≥ S.degree n S.room, ∀ f ∈ Submodule.map₂ (TensorProduct.mk ..) (S.sections g) (S.sections h), (∀ p, linear (D p) f = 0) → f ∈ S.thick n δ) ∧
      (∀ p, ζ p ∈ Submodule.map₂ (TensorProduct.mk ..) (S.sections s) (S.sections s)) ∧
      ∀ p, ∃ w ∈ nonZeroDivisors S.Ring, ∀ q ≥ p, ∀ a, linear (D p) (ζ q * a ⊗ₜ 1) = if p = q then w * a else 0 := by
  obtain ⟨D, ζ, a, b, inj, rest⟩ := (Jets.exists_coefficients (S.var Qbar)).choose_spec (size S pos d)
  have key {g} (l : S.degree n S.room ≤ g) : ∃ v, poles S • (S.embedded Qbar).unit (S.units n) + (S.embedded Qbar).unit v = g :=
    ⟨fun k => (g k - poles S * (S.units n k : ℕ)).toNat, funext fun k => show poles S * (S.units n k : ℕ) + (_ : ℕ) = g k by
      have : (poles S : ℤ) * (S.units n k : ℕ) ≤ g k := (l k).trans' (by unfold degree; gcongr; exact (room_spec S).2.2.2.2)
      beta_reduce; rw [Int.toNat_sub_of_le this, add_sub_cancel]⟩
  refine ⟨D, ζ, a, fun p g h f => b p g h f, fun g x h y => ?_, rest.1, fun p => rest.2 p⟩
  obtain ⟨v, rfl⟩ := key x; obtain ⟨w, rfl⟩ := key y; exact fun f => inj v w f

theorem size_le (pos : 0 < n) (d : δ ∈ Set.Ioc 0 1) (k) : (((size S pos d).t k - 1 : ℕ) : ℝ) ≤ if S.moving k then δ * n else 0 := by
  split_ifs with h
  · rw [Nat.cast_pred ((size S pos d).t_pos k)]; simpa [units, h] using (Nat.ceil_lt_add_one (mul_nonneg d.1.le n.cast_nonneg)).le
  · simp [Nat.sub_eq_zero_iff_le, units, h, d.2]

variable (n m) in
abbrev ideal : Submodule Qbar S.Ring := ((m.ideal (S.units n)).map S.reduce).restrictScalars Qbar

theorem mem_map₂ {P Q : Submodule Qbar S.Ring} (p : ∀ φ, slice φ (TensorProduct.comm Qbar _ _ z) ∈ P) (q : ∀ φ, slice φ z ∈ Q) : z ∈ Submodule.map₂ (TensorProduct.mk ..) P Q := by
  obtain ⟨π, e⟩ := P.subtype.exists_leftInverse_of_injective P.ker_subtype
  have : (P.subtype ∘ₗ π).rTensor _ z = z := by
    obtain ⟨y, h⟩ := mem_baseChange.2 p
    rw [(LinearEquiv.eq_symm_apply _).2 h.symm]; clear h
    induction y with | tmul a b => simp [show π b = b from LinearMap.congr_fun e b] | add _ _ a b => simp only [map_add, a, b]
  obtain ⟨y, h⟩ := mem_baseChange.2 q
  rw [← this, ← h]; clear h
  induction y with | tmul a b => exact Submodule.apply_mem_map₂ (TensorProduct.mk ..) (π a).2 b.2 | add _ _ a b => simpa only [map_add] using add_mem a b

theorem comm_twoSided {u m m'} (h : z ∈ twoSided u m m') : TensorProduct.comm Qbar _ _ z ∈ twoSided u m' m :=
  (sup_le (Ideal.map_le_iff_le_comap.2 fun _ k => Ideal.mem_sup_right (Ideal.mem_map_of_mem _ k)) (Ideal.map_le_iff_le_comap.2 fun _ k =>
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ k)) : twoSided u m m' ≤ (twoSided u m' m).comap (Algebra.TensorProduct.comm Qbar S.Ring S.Ring)) h

set_option backward.isDefEq.respectTransparency true in
theorem slice_twoSided (pos : 0 < n) (h : z ∈ twoSided (S.units n) .zero m) (φ) : slice φ z ∈ ideal n m := by
  rw [twoSided, Mark.map_zero (S.units_pos pos), Ideal.map_bot, bot_sup_eq] at h
  have : z ∈ (ideal n m).baseChange S.Ring := (SetLike.ext_iff.1 (Ideal.map_includeRight_eq (R := Qbar) (A := S.Ring) ((m.ideal (S.units n)).map S.reduce)) z).1 h
  exact mem_baseChange.1 this φ

variable (c) in
def Side (P : Problem S R α) (z : BivariateModule S R α) (t : S.Mark → S.Mark → Ideal (S.Ring ⊗[Qbar] S.Ring)) : Prop :=
  (∀ w ∈ P, ∑ a, z a * w.2 a ⊗ₜ 1 ∈ ((t .zero w.1).restrictScalars Qbar).baseChange R) ∧ ∀ k a, z a ∈ ((t (corner S c k) .zero).restrictScalars Qbar).baseChange R

set_option backward.isDefEq.respectTransparency true in
theorem Side.slice_mem {P : Problem S R α} {z t} (h : Side c P z t) (f : α → R) (k l) : slice l (∑ a, z a * f a ⊗ₜ 1) ∈ t (corner S c k) .zero := by
  have (v : R ⊗[Qbar] (S.Ring ⊗[Qbar] S.Ring)) (c : R) : slice l (v * c ⊗ₜ 1) = slice (l ∘ₗ .mulRight Qbar c) v := by induction v <;> simp [add_mul, *]
  rw [map_sum]; exact sum_mem fun a _ => by rw [this]; exact mem_baseChange.1 (h.2 k a) _

theorem axes_mem_corner (pos : 0 < n) {v : S.ι → ℕ} (k) (l : ⌈c * (S.units n k : ℕ)⌉₊ ≤ v k) : S.reduce (S.axes Qbar v 0) ∈ ideal n (corner S c k) :=
  (mem_mark pos).2 fun _ => Ideal.le_comap_map <| (raw_corner_eq_power pos c k).ge <| Ideal.mem_span_singleton.2 <| (pow_dvd_pow _ l).trans <| by
    simpa [axes] using Finset.dvd_prod_of_mem (fun k => S.reduce (.X ⟨k, S.axis 0 k⟩) ^ v k) (Finset.mem_univ k)

theorem corner_le (pos : 0 < n) {c' : ℝ} {k} (l : ⌈c' * (S.units n k : ℕ)⌉₊ ≤ ⌈c * (S.units n k : ℕ)⌉₊) : ideal n (corner S c k) ≤ ideal n (corner S c' k) :=
  mark_mono pos (by rw [raw_corner_eq_power pos, raw_corner_eq_power pos]; exact Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ l))

set_option maxHeartbeats 600000 in
theorem eventually_side (pos : 0 < η) (a : ℕ) (m : S.Mark) : ∀ᶠ δ in 𝓝 0, ∀ n (np : 0 < n) (d : δ ∈ Set.Ioc 0 1) (D : Jets.FirstVariableOperator (S.var Qbar)),
    (∀ i, D.Kills (Jets.affine (S.embedded Qbar) i ^ (size S np d).t i)) → letI c (k) := lowered S η k (lowered S η k a)
      ∀ t, t = twoSided (S.units n) ∨ t = flip (twoSided (S.units n)) → ∀ z, (∀ k, z ∈ t (corner S (a - δ) k) .zero) →
        (∀ k, linear D z ∈ ideal n (corner S (c k) k)) ∧ (z ∈ t .zero m → linear D z ∈ ideal n (mulAxisPower c (adjust (lowered S η) m))) := by
  filter_upwards [eventually_lower pos m, eventually_all.2 fun k => eventually_lower pos (corner S (lowered S η k a) k), eventually_le_nhds (lt_min pos one_half_pos)]
    with δ box boxes small n np d D kills t side z cor
  have down (k c) : lowered S η k c ≤ c := by unfold lowered; grind
  have one (k) : ideal n (corner S (a - δ) k) ≤ ideal n (corner S (lowered S η k a) k) := corner_le np <| by
    obtain rfl | ap := a.eq_zero_or_pos; · simp [lowered]
    have : (1 : ℝ) ≤ a := mod_cast ap
    obtain ⟨x, y⟩ := le_min_iff.1 small
    by_cases h : S.moving k
    · gcongr; rw [lowered, ite_eq_left ⟨h, by positivity⟩]; exact max_le (by linarith) (by linarith)
    · simpa [lowered, units, h] using Nat.le_of_pred_lt (m := a) ((Nat.lt_ceil (a := a - δ)).2 (by rw [Nat.pred_eq_sub_one, Nat.cast_pred ap]; linarith))
  have two (k) := (one k).trans (corner_le np (c' := lowered S η k (lowered S η k a)) (by gcongr; apply down))
  have three {k q} (h : q ∈ ideal n (corner S (a - δ) k)) : linear D (q ⊗ₜ 1) ∈ ideal n (corner S (lowered S η k (lowered S η k a)) k) :=
    mark_mono np (iSup_mono fun i => Ideal.map_mono <| by
      obtain rfl | e := eq_or_ne i k; · simp [adjust, corner]
      have : ⌈lowered S η i 1 * (S.units n i : ℕ)⌉₊ ≠ 0 := (Nat.ceil_pos.2 (mul_pos (by unfold lowered; grind) (Nat.cast_pos.2 (S.units_pos np i)))).ne'
      simp [adjust, corner, e, Mark.zero, Factor.Mark.product, Ideal.bot_pow this, -cast_units]) (boxes k n np d D kills q (one k h))
  have four : ideal n m ≤ ideal n (adjust (lowered S η) m) := mark_mono np <| iSup_mono fun i => Ideal.map_mono <| by
    rw [adjust, Factor.Mark.product, Factor.Mark.product, List.map_map]; exact List.prod_le_prod fun p _ => Ideal.pow_le_pow_right (by dsimp only; gcongr; apply down)
  have key {P T : Submodule Qbar S.Ring} (h : P = ⊤ ∨ P = ideal n m ∧ z ∈ t .zero m)
      (k : ∀ f ∈ P, ∀ q, (∀ k, q ∈ ideal n (corner S (a - δ) k)) → linear D (q ⊗ₜ 1) * f ∈ T ∧ q * linear D (f ⊗ₜ 1) ∈ T) : linear D z ∈ T := by
    have e (a b) := linear_mul D 1 a b
    simp only [one_mul] at e
    obtain rfl | rfl := side
    · exact (Submodule.map₂_le (r := T.comap (linear D))).2 (fun q a f b => show linear D (q ⊗ₜ f) ∈ T by rw [e, mul_comm]; exact (k f b q ((Submodule.mem_iInf _).1 a)).1)
        (mem_map₂ (fun φ => (Submodule.mem_iInf _).2 fun k => slice_twoSided np (comm_twoSided (cor k)) φ) fun φ => h.elim (· ▸ trivial) fun h => h.1 ▸ slice_twoSided np h.2 φ)
    · exact (Submodule.map₂_le (r := T.comap (linear D))).2 (fun f b q a => show linear D (f ⊗ₜ q) ∈ T by rw [e]; exact (k f b q ((Submodule.mem_iInf _).1 a)).2)
        (mem_map₂ (fun φ => h.elim (· ▸ trivial) fun h => h.1 ▸ slice_twoSided np (comm_twoSided h.2) φ) fun φ => (Submodule.mem_iInf _).2 fun k => slice_twoSided np (cor k) φ)
  exact ⟨fun k => key (.inl rfl) fun f _ q h => ⟨Ideal.mul_mem_right _ _ (three (h k)), Ideal.mul_mem_right _ _ (two k (h k))⟩, fun h => key (.inr ⟨rfl, h⟩) fun f m q h =>
    ⟨mul_mem_mulAxisPower np (three <| h ·) (four m), mul_mem_mulAxisPower np (fun k => two k (h k)) (box n np d D kills f m)⟩⟩

open Classical in
theorem sol_mulAxisPower {K : Type} (pos : 0 < n) (a : ℕ) (m : K → S.Mark) (f : K → α → R) (g) :
    Problem.sol (.range fun j : K ⊕ S.ι × α => (j.elim (mulAxisPower (fun _ => a) <| m ·) (corner S a ·.1), j.elim f (Pi.single ·.2 1))) (S.units n) g =
      (Problem.shift a (.range fun j => (m j, f j))).sol (S.units n) g := by
  have e {m m' : S.Mark} (h : raw n m = raw n m') := (mark_mono pos h.le).antisymm (mark_mono pos h.ge)
  ext; simp only [Problem.mem_sol, Problem.shift, Set.mem_union, or_imp, forall_and, Set.forall_mem_image, Set.forall_mem_range, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.map,
    e (raw_cornered_eq_shift_and_divisor pos a).1, fun i => e ((raw_cornered_eq_shift_and_divisor (m := .zero) pos a).2 i), id]

end Omega

open Omega in
def Germs.Upper (γ : Germs F R) (V : Problem S F α) (a c : ℕ) (b : S.ι → ℝ) (w δ : ℝ) : Prop := ∀ d : δ ∈ Set.Ioc 0 1, ∀ᶠ i in γ.filter, ∀ A B : Submodule R (BivariateModule S R α),
      A ⊔ B ≤ .pi .univ (fun _ => (Submodule.map₂ (TensorProduct.mk ..) (S.sections (γ.round (b · + c) i)) (S.sections (γ.round (fun _ => a) i))).baseChange R) →
      (∀ z ∈ A, Side (c - δ) (Problem.map (γ.rise i) V) z (twoSided (γ.un S i))) → (∀ z ∈ B, Side (c - δ) (Problem.map (γ.rise i) V) z (flip (twoSided (γ.un S i)))) →
        exc (A ⊔ B) (.pi .univ fun _ => ((S.thick (γ.n i) δ).restrictScalars Qbar).baseChange R) ≤ (size S (γ.pos i) d).rank * (w * S.volume (γ.n i))

set_option maxHeartbeats 600000 in
open Omega in
theorem Germs.exists_upper (γ : Germs F R) (W : Problem S F α) {a : ℕ} (c : ℕ) {b : S.ι → ℝ} (ha : S.room ≤ a) (hb : ∀ k, S.room ≤ b k) {w} (lt : γ.dim W (b · + a) < w) :
    ∃ V ⊆ W, V.Finite ∧ ∀ᶠ δ in 𝓝 0, γ.Upper V a c b w δ := by
  classical
  obtain ⟨s, lt⟩ := ((γ.tendsto_dim_part W _).eventually_lt_const lt).exists
  obtain ⟨w', lt, gap⟩ := exists_between lt
  have fin := W.part_finite s
  refine ⟨_, W.part_subset s, fin, ?_⟩
  generalize W.part s = V at lt fin
  have := fin.fintype
  obtain ⟨η, p, near⟩ := Problem.exists_near (R := R) (α := α) (a := (b · + a + c)) (fun j : V ⊕ S.ι × α => j.elim (mulAxisPower (fun _ => c) ·.1.1) (corner S c ·.1))
    (fun k _ => by have := pos_of_high hb k; positivity) (sub_pos.2 gap)
  filter_upwards [eventually_all.2 fun v : Option V => eventually_side (half_pos p) c (v.elim .zero (·.1.1)),
    ((continuous_const_mul (poles S : ℝ)).tendsto' 0 0 (mul_zero _)).eventually_le_const (half_pos p)] with δ side small d
  filter_upwards [γ.tendsto.eventually (near.and ((tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos p)).eventually_ge_atTop 1)),
    (γ.tendsto_rise (Problem.tame_size _) fin).eventually_le_const lt] with i ⟨near, large⟩ dim A B top left right
  obtain ⟨D, -, kills, deg, inj, -⟩ := exists_taylor (S := S) (γ.pos i) d
  let e (k) := lowered S (η / 2) k (lowered S (η / 2) k c)
  have close (k) : (0 < (c : ℝ) ↔ 0 < e k) ∧ |c - e k| ≤ if S.moving k then η else 0 := by unfold e lowered; grind
  specialize near (Sum.elim (mulAxisPower e <| adjust (lowered S (η / 2)) ·.1.1) fun p => corner S (e p.1) p.1)
    (γ.round (b · + c) i + γ.round (fun _ => a) i + fun k => (poles S * ((size S (γ.pos i) d).t k - 1 : ℕ) : ℤ)) (·.elim (γ.rise i ∘ ·.1.2) (Pi.single ·.2 1))
    (Sum.rec (fun v k => .cons ⟨rfl, close k⟩ ((near_lower (half_pos p) k).imp (by grind))) fun q k => by
      obtain rfl | n := eq_or_ne k q.1; exacts [by simpa [corner] using close _, by simp [corner, n]; grind]) fun k => by
    have le := size_le (S := S) (γ.pos i) d k
    rw [Pi.add_apply, Pi.add_apply, show γ.round (fun _ => a) i = _ from γ.round_int a i, ← congrFun (γ.round_add ..) k, round, add_right_comm _ (c : ℝ), un, units]
    split_ifs at le ⊢
    · rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (sub_nonneg.2 (le_add_of_le_of_nonneg (Int.le_ceil _) (by positivity)))]
      grw [le, ← mul_assoc, small, Int.ceil_lt_add_one]; linarith
    · simp [Nat.cast_nonpos.1 le, -size_t]
  rw [sol_mulAxisPower (γ.pos i) c (fun v : V => v.1.1), show (fun k => ⌈(b k + a + c) * _⌉) = _ from .trans (by simp [round, funext_iff]) (γ.round_add (b · + a) c i),
    S.divides_room.sol_shift _ c (γ.un_pos_blocks S i) (γ.le_round (fun k => le_add_of_le_of_nonneg (hb k) a.cast_nonneg) i)] at near
  replace near := (sub_le_iff_le_add.1 (abs_le.1 near).2).trans (add_le_add_right realDim_map_le₂ _)
  generalize hP : Problem.sol (S := S) (R := R) (α := α) (.range fun j : V ⊕ S.ι × α => _) _ _ = P at near
  have : FinDim R P := hP ▸ inferInstance
  have := finDim_of_le top
  let L := LinearMap.pi fun p => ((linear (D p)).baseChange R).compLeft α
  have slices (p z a l) : slice l (L z p a) = linear (D p) (slice l (z a)) := slice_baseChange ..
  have mem {t z} (m : z ∈ A ⊔ B) (h : Side (c - δ) (Problem.map (γ.rise i) V) z t) (o : t = twoSided (γ.un S i) ∨ t = flip (twoSided (γ.un S i))) :
      L z ∈ Submodule.pi .univ fun _ => P := fun p _ => by
    refine hP ▸ Problem.mem_sol.2 ⟨fun a => mem_baseChange.2 fun l => slices .. ▸ deg p _ _ _ (mem_baseChange.1 (top m a trivial) l), Set.forall_mem_range.2 fun j => ?_⟩
    have key (v) (f : α → R) (l) := side v _ (γ.pos i) d (D p) (kills p) t o (slice l (∑ a, z a * f a ⊗ₜ 1)) fun k =>
      h.slice_mem f k l
    have e (f : α → R) : ∑ a, L z p a * f a ⊗ₜ 1 = (linear (D p)).baseChange R (∑ a, z a * f a ⊗ₜ 1) := by simp only [map_sum, baseChange_mul]; rfl
    rw [e, mem_baseChange]; simp only [slice_baseChange]
    intro l
    rcases j with v | q
    · have := (key (some v) (γ.rise i ∘ v.1.2) l).2 (mem_baseChange.1 (h.1 _ ⟨v.1, v.2, rfl⟩) l); exact this
    · have := (key none (Pi.single q.2 1) l).1 q.1; exact this
  refine .trans (b := exc (A ⊔ B) L.ker) (sub_le_sub_left (realModuleDim_mono (le_inf inf_le_left fun z m => ?_)) _) ?_
  · refine Submodule.mem_pi.2 fun a t => mem_baseChange.2 fun l => ?_
    exact inj _ (γ.le_round (fun k => le_add_of_le_of_nonneg (hb k) c.cast_nonneg) i) _ (γ.le_round (fun _ => Nat.cast_le.2 ha) i) _ (mem_baseChange.1 (top m.1 a t) l) fun p => by
      rw [← slices, m.2]; exact map_zero _
  rw [div_le_iff₀ (γ.volume_pos S i), Problem.map, Set.image_eq_range] at dim
  have le : (A ⊔ B).map L ≤ .pi .univ fun _ => P := Submodule.map_le_iff_le_comap.2
    (sup_le (fun z m => mem (Submodule.mem_sup_left m) (left z m) (.inl rfl)) fun z m => mem (Submodule.mem_sup_right m) (right z m) (.inr rfl))
  grw [exc_ker_eq_rdim_map, realModuleDim_mono le, Marked.rdim_submodule_pi_eq_sum, Fin.sum_const, nsmul_eq_mul,
    near.trans (add_le_add_right dim _), S.cast_volume]
  linarith

end GaussianVarieties
