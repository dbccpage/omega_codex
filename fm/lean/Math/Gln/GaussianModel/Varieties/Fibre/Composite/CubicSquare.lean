import Gln.GaussianModel.Varieties.Fibre.Composite.CompositeClass

noncomputable section
namespace GaussianVarieties.Fibre.Generic
open Filter RamanujanBound Contract GaussianCohomology GaussianFoundations.Laurent Weil CategoryTheory MonoidalCategory
open CartesianMonoidalCategory hiding lift
open CartesianMonoidalCategory renaming lift → couple

section
open Super Super.H
variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {E X Y : C} {T : Super E} (b : T.A (E ⊗ E)) {p : ℕ}

def composeH : T.H (X ⊗ E) →ₗ[ℂ] T.H (E ⊗ Y) →ₗ[ℂ] T.H (X ⊗ Y) := ((LinearMap.mul ℂ _).compl₁₂ (H.pull (couple (fst (X ⊗ Y) (E ⊗ E) ≫ fst ..) (snd .. ≫ fst ..))).toLinearMap
  (.mulLeft ℂ (H.pull (snd ..) (of b)) ∘ₗ (H.pull (couple (snd .. ≫ snd ..) (fst .. ≫ snd ..))).toLinearMap)).compr₂ H.int

theorem of_compose (u : T.A (X ⊗ E)) (v : T.A (E ⊗ Y)) : of (compose T.toTheory b u v) = composeH b (of u) (of v) := by
  rw [compose, of_int, mul_comm (T.pull _ b), mul_assoc, map_mul of, map_mul of, of_pull, of_pull, of_pull]; rfl

theorem composeH_box (a e) (v : T.H (E ⊗ Y)) : composeH b (H.pull (fst X E) a * H.pull (snd ..) e) v =
    H.pull (fst ..) a * H.pull (snd ..) (H.pull (snd Y _) (H.pull (fst E E) e * of b) * H.pull (couple (snd .. ≫ snd ..) (fst ..)) v).int := by
  rw [H.pull_int, ← H.int_mul]; simp [composeH, mul_assoc, -H.int_mul]

theorem half_composeH (z : T.Symmetry) (u : T.H (X ⊗ E)) (v : T.H (E ⊗ Y)) : z.half (composeH b u v) = composeH b (z.half u) v := by
  induction u using box_induction with
  | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]
  | box a b => simp only [composeH_box, z.half_box]

variable (p) in
def Sees : Prop := ∃ e e' : T.H E, e.par = (-1 : ℂ) ^ p • e ∧ e'.par = (-1 : ℂ) ^ p • e' ∧ (H.pull (fst ..) e * of b * H.pull (snd ..) e').chi ≠ 0

variable {b}

theorem Sees.mul (h : Sees b p) {u v : T.A E} (x : IsUnit u) (y : IsUnit v) : Sees (T.pull (fst ..) u * b * T.pull (snd ..) v) p := by
  obtain ⟨⟨e, e', s, t, n⟩, ⟨u', x⟩, v', y⟩ := And.intro h (And.intro x.exists_left_inv y.exists_right_inv)
  refine ⟨e * of u', of v' * e', by simp [s], by simp [t], ne_of_eq_of_ne (congrArg _ ?_) n⟩
  trans H.pull (fst ..) (e * of (u' * u)) * of b * H.pull (snd ..) (of (v * v') * e')
  exacts [by simp only [map_mul, of_pull, mul_assoc], by simp [x, y]]

theorem Sees.sub (h : Sees b 1) (u v) : Sees (T.pull (fst ..) u * T.pull (snd ..) v - b) 1 := h.imp fun e ⟨e', s, t, n⟩ => ⟨e', s, t, by
  have : (e * of u).chi = 0 := self_eq_neg.1 ((H.chi_par (e * of u)).symm.trans (by rw [map_mul H.par, s]; simp))
  rw [map_sub, mul_sub, sub_mul, map_sub, map_mul of, of_pull, of_pull, ← mul_assoc, ← map_mul, mul_assoc, ← map_mul, ← box_tmul, chi_box, this]; simpa⟩

theorem sees_Δ : Sees (T.Δ E) 1 := by
  have odd (j) : (spinor (T := T) j).par = (-1 : ℂ) ^ 1 • spinor j := by ext <;> simp [spinor]
  refine ⟨spinor false, spinor true, odd _, odd _, ?_⟩
  have := H.int_Δ (H.pull (fst ..) (spinor false) * H.pull (snd ..) (spinor (T := T) true)) (𝟙 E)
  rw [Category.comp_id, lift_fst_snd, H.pull_id, ← mul_assoc, show of (T.Δ E) * H.pull (fst ..) (spinor false) =
    H.pull (fst ..) (spinor false) * of (T.Δ E) from by rw [H.mul_eq (of _), par_of]; module] at this
  rw [← show _ = H.chi _ from T.chi_int _]; change H.chi (H.int _) ≠ 0
  rw [this, map_mul (H.pull _), H.pull_pull, H.pull_pull, ← neg_neg (_ * _), ← of_m]; simp [H.chi]

theorem sees_one : Sees (1 : T.A (E ⊗ E)) 0 := ⟨of (T.m false true (𝟙 _) (𝟙 _)), of (T.m false true (𝟙 _) (𝟙 _)), by simp, by simp, by rw [map_one, mul_one, ← box_tmul, chi_box]; simp [H.chi]⟩

theorem eq_zero_of_sees {b : ℕ → T.A (E ⊗ E)} (h : ∀ p ≤ 1, Sees (b p) p) (ℓ : Module.Dual ℂ (T.A (X ⊗ Y))) (z : ∀ p ≤ 1, ∀ u v, ℓ (compose T.toTheory (b p) u v) = 0) (x) : ℓ x = 0 := by
  have even {X} {a : T.H X} (h : a.par = a) : of a.even = a := by rw [of_even, h]; module
  have (p) (l : p ≤ 1) (a : T.H X) (a' : T.H Y) (s : a.par = (-1 : ℂ) ^ p • a) (t : a'.par = (-1 : ℂ) ^ p • a') : ℓ (box (a ⊗ₜ a')).even = 0 := by
    obtain ⟨e, e', u, v, n⟩ := h p l
    have := of_compose (b p) (box (a ⊗ₜ e)).even (box (e' ⊗ₜ a')).even
    rw [even (by simp [s, u, smul_smul, ← mul_pow]), even (by simp [t, v, smul_smul, ← mul_pow]), box_tmul, box_tmul, composeH_box, map_mul (H.pull (couple ..)),
      H.pull_pull, H.pull_pull, lift_fst, lift_snd, ← H.pull_pull, ← mul_assoc, ← map_mul, H.int_mul_fst, H.int_snd] at this
    refine (mul_eq_zero.1 (.trans ?_ ((congrArg (ℓ ·.even) this).symm.trans (z p l ..)))).resolve_left n
    simp only [smul_mul_assoc, one_mul, map_smul, mul_smul_comm, box_tmul, smul_eq_mul]
  change ℓ (of x).even = 0
  induction of x using box_induction with
  | add _ _ a b => rw [map_add, map_add, a, b, add_zero]
  | box a a' =>
    have k : ℓ (box (a.par ⊗ₜ a'.par)).even = ℓ (box (a ⊗ₜ a')).even := .trans (by simp [-even_par]) (congrArg ℓ (even_par (box (a ⊗ₜ a'))))
    have := congr($(this 0 zero_le_one (a + a.par) (a' + a'.par) (by simp [add_comm]) (by simp [add_comm])) + $(this 1 le_rfl (a - a.par) (a' - a'.par) (by simp) (by simp)))
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_sub, TensorProduct.sub_tmul, map_add, map_sub, k] at this
    rw [← box_tmul]; linear_combination this / 4

end

variable {A F R : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Module.Flat A Qbar] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R]
  {T : Blocks} {Z : Variety A}

section
set_option backward.isDefEq.respectTransparency false
open Jets Matrix
variable (C : Variety Qbar) [e : Embedded Z T] [Base Z] [e' : Embedded C T]

variable (R) in
theorem exists_chain {E : Contract.Ord (Z.prod Z)} {a c M} (h : E.Models a (Sum.elim 1 1) M) (k : E.Summand (Sum.elim 1 1) (c + a)) :
    ∃ (tw n : _) (B : Chain Z 1 tw n) (g : _), chainClass R C B = ClassSpace.twist g (lift R (C.prod C) M) := by
  choose ρ row fix using k
  let u : (T.prod T).ι → ℕ := Sum.elim 1 1
  let x := Embedded.axes (X := Z.prod Z) .prod u
  let f : Jets.Arrow x (c + a) (Word (Z.prod Z) u E.word) :=
   ⟨.of (Fin ((T.prod T).width + 1) × Word (Z.prod Z) u E.word), .of fun p => ρ p.1 p.2, fun j => .of fun p q => if (j, p) = q then 1 else 0,
    fun p q => show _ ∈ (Z.prod Z).deg _ by rw [sub_zero]; exact (row p.1 p.2).2 q, fun j p q => show (if (j, p) = q then 1 else 0) ∈ (Z.prod Z).deg _ by split_ifs <;> simp [Variety.one_mem],
    fun j => funext fun p => .trans (by rw [Matrix.mul_assoc]; exact congrArg (ρ p.1 p.2 ᵥ* ·) (by ext; simp [mul_apply])) (fix j _ le_rfl _ (row p.1 p.2))⟩
  obtain ⟨U, d, h', p, q, r, before, -⟩ := f.exists_right
  choose next spec _ using fun W (g : Jets.Arrow x (c + a) W) => g.exists_left
  let L (n : ℕ) : Σ W, Jets.Arrow x (c + a) W := n.rec ⟨_, f⟩ fun _ g => ⟨_, next _ g.2⟩
  have split {W} {g : Jets.Arrow x (c + a) W} {f} (b : g.Before f) (n : ℕ) :
      x.scale.Splits (c + a) (-(c + a : ℕ) * (n + 2 : ℕ)) (-(c + a : ℕ) * (n + 1 : ℕ)) (-(c + a : ℕ) * n) f.d g.d :=
    ⟨f.maps.cast (by push_cast; ring), g.maps.cast (by push_cast; ring), b.1, fun j =>
      ⟨_, _, (g.maps' j).cast (by push_cast; ring), (f.maps' j).cast (by push_cast; ring), (b.2 j).trans (Jets.pow_eq j).symm⟩⟩
  refine ⟨fun n => -(c + a : ℕ) * n, c + a, ⟨fun | 0 => U | n + 1 => (L n).1, fun | 0 => d | n + 1 => (L n).2.d, fun | 0 => split before 0 | n + 1 => split (spec _ (L n).2) (n + 1)⟩,
    -(a • Embedded.unit .prod (Sum.elim 1 1)), ?_⟩
  rw [h.choose_spec.lift_eq (R := R) (T := .range (f.d.map (change₂ Z C).ring)) (c := c + a) (by simp) (Set.forall_mem_range.2 fun p => ⟨c + a, le_add_self, _, row p.1 p.2, rfl⟩) ?_]
  · rw [ClassSpace.twist_twist, neg_add_cancel, ClassSpace.twist_zero]; rfl
  rintro b l _ ⟨v, m, rfl⟩ j
  refine Set.mem_of_eq_of_mem (.trans (funext fun q => ?_) (vecMul_eq_sum ((change₂ Z C).ring ∘ v) ((ρ j).map (change₂ Z C).ring)))
    (sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, p), rfl⟩))
  rw [← RingHom.map_vecMul, fix j b l v m]; simp

omit [Module.Flat A Qbar] in
variable (Z) in
theorem map_thick (t) : (e.thick t).map (change₂ Z C).ring = e'.thick t := by
  have l (a) : (change₂ Z C).ring ((Z.fst Z).ring a) = (C.fst C).ring ((e.change e').ring a) := (change_tmul a 1).trans (by rw [map_one]; rfl)
  have r (a) : (change₂ Z C).ring ((Z.snd Z).ring a) = (C.snd C).ring ((e.change e').ring a) := (change_tmul 1 a).trans (by rw [map_one]; rfl)
  simp only [Embedded.thick, Ideal.map_iSup, Ideal.map_pow, Embedded.diag, Ideal.map_span, ← Set.range_comp, Function.comp_def, Embedded.minor, map_sub, map_mul, l, r, e.change_system]

theorem exists_chain_of (P : ClassSpace (C.prod C) R → Prop) (twist : ∀ g x, P x → P (ClassSpace.twist g x)) (jet : ∀ g (n : ℕ) x, P x → P (n • ClassSpace.twist g 1 - x * .ord R (layers (C.prod C) (Sum.elim 1 1))))
    (start : P (1 - CorrespondenceSpace.mult (.ord R (layers C 1)))) : ∃ (tw n : _) (B : Chain Z 1 tw n), P (chainClass R C B) := by
  let I := (e'.thick 1).comap (change₂ Z C).ring
  have : (Z.prod Z).Homog I := .of_mod <| (Z.prod Z).O.homog_of_proj fun g a h => by
    refine Set.mem_of_eq_of_mem (s := (e'.thick 1 : Set (C.prod C).A)) ?_ ((C.prod C).O.proj_mem_of_mem (S := e'.thick 1) h ((change₂ Z C).deg g))
    refine (Z.prod Z).O.induction (P := fun a => (change₂ Z C).ring ((Z.prod Z).O.proj g a) = (C.prod C).O.proj ((change₂ Z C).deg g) ((change₂ Z C).ring a))
      (fun d a m => ?_) (fun _ _ a b => by simp only [map_add, a, b]) a
    obtain rfl | n := eq_or_ne d g
    · rw [Variety.Mod.proj_of_mem _ m, (C.prod C).O.proj_of_mem ((change₂ Z C).map_mem m)]
    · rw [Variety.Mod.proj_of_ne _ m n, (C.prod C).O.proj_of_ne ((change₂ Z C).map_mem m) ((extension (C.prod C) (Z.prod Z).O).injective.ne n), map_zero]
  have pos : ∀ k : (T.prod T).ι, 0 < Sum.elim (1 : T.ι → ℕ) 1 k := by simp
  obtain ⟨a, room, long, good⟩ := ((eventually_roomy (Z.prod Z)).and ((eventually_summand (Z.prod Z)).and (Jets.eventually_goodFrom _ ((Z.prod Z).O.sub I)))).exists
  obtain ⟨l, long⟩ := long.exists
  have m := models_ideal (fun _ => I) (room.line pos) (good _ pos) fun r n f m => (Ideal.unit_mul_mem_iff_mem (e'.thick 1)
    ((show algebraMap A Qbar r ≠ 0 by simpa [Algebra.algebraMap_eq_smul_one]).isUnit.map (algebraMap ..))).1 (by rwa [← Variety.Map.Linear.commutes (f := change₂ Z C), ← map_mul, ← Algebra.smul_def])
  obtain ⟨c, k⟩ := long _ (List.length_replicate (a := 2 * a)) (by simp)
  obtain ⟨M, h, p⟩ : ∃ M, ((List.replicate l (2 * a)).foldr (fun d E => E.omega d) (Ord.ideal fun _ => I)).Models a (Sum.elim 1 1) M ∧ P (lift R (C.prod C) M) := by
    refine List.foldrRecOn (motive := fun E : Contract.Ord (Z.prod Z) => ∃ M, E.Models a (Sum.elim 1 1) M ∧ P (lift R (C.prod C) M)) _ _ ⟨_, m, ?_⟩ fun E ⟨M, m, p⟩ d o => ?_
    · obtain ⟨u, b⟩ := exists_pull_ideal I (e'.thick 1) (by unfold I; rw [← map_thick Z C]; exact Ideal.map_comap_map ..)
      rw [lift_twist, lift, ClassSpace.ord_of_isoOn u (.of_bijective b), Product.ord_sub, ord_thick]; exact twist _ _ start
    classical
    obtain rfl := List.eq_of_mem_replicate o
    obtain ⟨K, k, -, -, -, ι, π, q⟩ := room.omega pos m le_rfl
    refine ⟨K, k, ?_⟩
    rw [eq_sub_of_add_eq (lift_add q.zero q.out .of_finite).symm, room.lift_jet pos (by omega) m.choose_spec.nice, lift, ClassSpace.ord_congr (Variety.Map.pullPi ..), ord_pi, ← lift,
      lift_twist, lift_O, Finset.sum_const, ← ClassSpace.twist_mul]
    exact jet _ _ _ (twist _ _ p)
  obtain ⟨_, _, B, g, eq⟩ := exists_chain R C h (k _ pos _ _ m)
  exact ⟨_, _, B, eq ▸ twist _ _ p⟩

theorem twist_prod (g : (C.prod C).G) : ClassSpace.twist g (1 : ClassSpace (C.prod C) R) = ClassSpace.pull (C.fst C) (ClassSpace.twist (X := C) g.1 1) * ClassSpace.pull (C.snd C) (ClassSpace.twist (X := C) g.2 1) := by
  simp only [ClassSpace.pull_twist, ClassSpace.pull_one, ← ClassSpace.twist_eq_mul, ClassSpace.twist_twist]; exact congrArg (ClassSpace.twist · 1) (Prod.ext (add_zero _).symm (zero_add _).symm)

variable (P : ClassSpace (C.prod C) R → Prop) (twist : ∀ g x, P x → P (ClassSpace.twist g x))
include twist

theorem exists_chain_one (h : P 1) : ∃ (tw n : _) (B : Chain Z 1 tw n), P (chainClass R C B) := by
  obtain ⟨a, room, word⟩ := ((eventually_roomy (Z.prod Z)).and (eventually_summand_word (Z.prod Z))).exists
  obtain ⟨_, _, B, g, eq⟩ := exists_chain R C (room.unit (by simp)) ((word [] (by simp)).choose_spec _ (by simp))
  exact ⟨_, _, B, by rw [eq, lift_twist, lift_O]; exact twist _ _ (twist _ _ h)⟩

theorem exists_chain_Δ (mul : ∀ {x}, P x → ∀ {u v}, IsUnit u → IsUnit v → P (x * (ClassSpace.pull (C.fst C) u * ClassSpace.pull (C.snd C) v)))
    (sub : ∀ u v {x}, P x → P (ClassSpace.pull (C.fst C) u * ClassSpace.pull (C.snd C) v - x)) (h : P (CorrespondenceSpace.Δ C)) : ∃ (tw n : _) (B : Chain Z 1 tw n), P (chainClass R C B) := by
  have one {S} {Y : Variety Qbar} [e : Embedded Y S] : ClassSpace.ord R (layers Y 1) = .ord R (e.layer 0) := by simp [ord_layers, Jets.below]; rfl
  have unit : IsUnit (ClassSpace.ord R (e'.layer 0)) := by simpa [card_orders] using (nilpotent_bundle (R := R) (bundleOfRank_layer C 0)).isUnit_add_one
  refine exists_chain_of C P twist (fun g n x h => ?_) ?_
  · rw [twist_prod, ← smul_mul_assoc, ← map_nsmul, Sum.elim_one_one, one, ← Sum.elim_zero_zero, ord_layer_prod]; exact sub _ _ (mul h unit unit)
  have := sub 1 1 (mul h unit isUnit_one)
  rw [ClassSpace.pull_one, ClassSpace.pull_one, mul_one, mul_one] at this
  rw [one]; exact (congrArg (P <| 1 - ·) (by rw [mul_comm]; simp [CorrespondenceSpace.mult, CorrespondenceSpace.Δ, ← ClassSpace.push_pull_mul])).mp this

end

variable [IsHard (lin R)] [AlgClosed R] (γ : Germs F R) (Z) [Embedded Z E.S] [Jets.Base Z]

def toA (W : Obj) : Λ W.var γ →ₐ[ℝ] (super γ).A W := (scaledCurve γ).real

theorem toA_pull {V W : Obj} (f : V ⟶ W) (x) : toA γ V (Λ.pull f.map x) = (super γ).pull f (toA γ W x) := (scaledCurve γ).real_pull ..

def Shows (p : ℕ) (x : ClassSpace (E ⊗ E).var R) : Prop := ∃ b, γ.LimCl (fun _ => x) b ∧ Sees (toA γ (E ⊗ E) b) p

theorem exists_const (u : ClassSpace E.var R) : ∃ x, γ.LimCl (fun _ => u) x ∧ (IsUnit u → IsUnit x) :=
  have l (u : ClassSpace E.var R) := Λ.lim_const (X := E.var) γ (fun _ => rfl) u
  ⟨_, l u, fun h => have ⟨v, k⟩ := h.exists_right_inv; .of_mul_eq_one _ (((l u).mul (l v)).unique .one fun _ => k)⟩

variable {γ}

theorem Shows.mul {p x} (h : Shows γ p x) {u v : ClassSpace E.var R} (a : IsUnit u) (b : IsUnit v) : Shows γ p (x * (ClassSpace.pull (fst E E).map u * ClassSpace.pull (snd E E).map v)) :=
  have ⟨_, l, h⟩ := h; have ⟨s, m, i⟩ := exists_const γ u; have ⟨t, n, j⟩ := exists_const γ v
  ⟨_, (((m.pull (fst E E).map).mul l).mul (n.pull (snd E E).map)).congr fun _ => by beta_reduce; ring, by
    rw [map_mul, map_mul, toA_pull, toA_pull]; exact h.mul ((i a).map (toA γ E)) ((j b).map (toA γ E))⟩

theorem Shows.twist {p} (g x) (h : Shows γ p x) : Shows γ p (ClassSpace.twist g x) := by
  have (g : E.var.G) : IsUnit (ClassSpace.twist g 1 : ClassSpace E.var R) := by simpa using (nilpotent_twist (R := R) (Y := E.var) g).isUnit_one_sub
  rw [ClassSpace.twist_eq_mul, mul_comm]; exact (congrArg (fun y => Shows γ p (x * y)) (twist_prod E.var g)).mpr (h.mul (this g.1) (this g.2))

theorem Shows.sub (u v) {x} : Shows γ 1 x → Shows γ 1 (ClassSpace.pull (fst E E).map u * ClassSpace.pull (snd E E).map v - x) := fun ⟨_, l, h⟩ =>
  have ⟨s, m, _⟩ := exists_const γ u; have ⟨t, n, _⟩ := exists_const γ v
  ⟨_, ((m.pull (fst E E).map).mul (n.pull (snd E E).map)).sub l, by rw [map_sub, map_mul, toA_pull, toA_pull]; exact h.sub _ _⟩

theorem shows_Δ : Shows γ 1 (CorrespondenceSpace.Δ E.var) :=
  have : toA γ (E ⊗ E) (Λ.Δ E.var γ) = (super γ).Δ E := (scaledCurve γ).real_Δ
  ⟨Λ.Δ E.var γ, (Germs.LimCl.Δ (X := E.var)).congr fun _ => by simp [Blocks.volAt, Blocks.vol, Blocks.units, show ∀ k, E.S.moving k = false from fun _ => rfl], this.symm ▸ sees_Δ⟩

variable (γ) in
theorem exists_shows : ∀ p ≤ 1, ∃ (tw n : _) (B : Chain Z 1 tw n), Shows γ p (chainClass R E.var B)
  | 0, _ => exists_chain_one E.var (Shows γ 0) Shows.twist ⟨1, .one, (map_one (toA γ (E ⊗ E))).symm ▸ sees_one⟩
  | 1, _ => exists_chain_Δ E.var (Shows γ 1) Shows.twist Shows.mul Shows.sub shows_Δ

end GaussianVarieties.Fibre.Generic
