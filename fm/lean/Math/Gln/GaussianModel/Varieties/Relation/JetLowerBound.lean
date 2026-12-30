import Gln.GaussianModel.Varieties.Relation.JetUpperBound

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked TensorProduct Blocks
variable {S : Blocks} {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α]

namespace Omega
variable {n : ℕ} {P : Problem S R α} {g g' h h' k : S.ι → ℤ}

set_option backward.isDefEq.respectTransparency false in
theorem sections_add (a : 0 ≤ g) (b : 0 ≤ h) : S.sections (g + h) ≤ S.sections g * S.sections h := by
  let e := S.embedded Qbar
  have key {g : S.ι → ℤ} (a : 0 ≤ g) : ∏ i, e.linear i ^ (g i).toNat ≤ (S.var Qbar).deg g := by
    refine le_of_le_of_eq (b := (S.var Qbar).deg (∑ i, (g i).toNat • (e.system i).deg)) ?_ (congrArg _ (show ∑ i, (g i).toNat • Pi.single i 1 = g from funext fun i => by
      simpa [Pi.single_apply] using a i))
    induction (Finset.univ : Finset S.ι) using Finset.cons_induction with
    | empty => exact Submodule.one_le.2 (S.var Qbar).one_mem
    | cons i s _ ih => rw [Finset.prod_cons, Finset.sum_cons]; exact Submodule.mul_le.2 fun _ x _ y => (S.var Qbar).mul_mem (e.linear_pow_le i _ x) (ih y) rfl
  refine (e.deg_le_prod (g + h)).trans (le_of_eq_of_le ?_ (mul_le_mul' (key a) (key b)))
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, Int.toNat_add (a i) (b i), pow_add]

variable (n P g h) in
def multiples := ⨆ f ∈ S.sections h, (P.sol (S.units n) g).map (mul R α f)

theorem mem_multiples {f v} (a : f ∈ S.sections h) (b : v ∈ P.sol (S.units n) g) : mul R α f v ∈ multiples n P g h :=
  Submodule.mem_iSup_of_mem f (Submodule.mem_iSup_of_mem a ⟨v, b, rfl⟩)

instance : FinDim R (multiples n P g h) :=
  finDim_of_le (B := P.sol (S.units n) (g + h)) (iSup₂_le fun _ d => Submodule.map_le_iff_le_comap.2 fun _ m => mul_mem_sol m d fun _ => rfl)

theorem multiples_le (l : g ≤ g') (pos : 0 ≤ h') (e : g + h = g' + h') : multiples n P g h ≤ multiples n P g' h' := iSup₂_le fun f d => Submodule.map_le_iff_le_comap.2 fun v m => by
  rw [show h = h' + (g' - g) by linear_combination e] at d
  refine Submodule.mul_induction_on (C := fun f => mul R α f v ∈ multiples n P g' h') (sections_add pos (sub_nonneg.2 l) d) (fun a x b y => ?_) fun _ _ a b => ?_
  · rw [map_mul]; exact mem_multiples x (mul_mem_sol m y (by simp))
  · rw [map_add]; exact add_mem a b

theorem map_multiples {f} (d : f ∈ S.sections k) (e : ∀ i, k i + h i = h' i) : (multiples n P g h).map (mul R α f) ≤ multiples n P g h' :=
  Submodule.map_le_iff_le_comap.2 (iSup₂_le fun _ x => Submodule.map_le_iff_le_comap.2 fun _ m => by have := mem_multiples (mul_mem_sections d x e) m; rwa [map_mul] at this)

theorem exc_multiples_le_homology_add {v : S.ι → ℕ} (le : v ≤ S.units n) (a : ∀ i, k i + (S.width + 1) * (S.units n i : ℕ) = g' i + v i) (b : ∀ i, v i + h i = h' i) :
    exc (P.sol (S.units n) fun i => g' i + v i) (multiples n P g h') ≤ P.homology (S.units n) k + (S.width + 1) * exc (P.sol (S.units n) g') (multiples n P g h) := by
  let d := Problem.koszul S R α (S.units n)
  let C := P.chains (S.units n) k
  let π := LinearMap.proj (R := R) (φ := fun _ : Finset (Fin (S.width + 1)) => α → R ⊗[Qbar] S.Ring)
  have top : P.sol (S.units n) (fun i => g' i + v i) ≤ (C ⊓ d.ker).map (π .univ) := fun r m => ⟨Pi.single .univ r, ⟨fun T _ => by
    obtain rfl | n := eq_or_ne T .univ; exacts [by simpa [a, -cast_units] using m, by simp [n]], funext fun T => by
      simp only [d, koszul_eq, Jets.kos_apply]
      exact Finset.sum_eq_zero fun j _ => by simp [show T.erase j ≠ .univ from fun e => by simpa using congr(j ∈ $e)]⟩, by simp [π]⟩
  have sub : C.map d ≤ C ⊓ d.ker := le_inf P.map_chains_le (by rintro _ ⟨r, -, rfl⟩; exact Problem.koszul_koszul r)
  grw [excess_mono₄ top le_rfl, excess_map_eq_excess_comap, excess_triangle₅ (C.map d), excess_of_ge₃ sub, excess_map_eq_excess_comap]
  refine add_le_add (by rw [Problem.homology]; linarith [realModuleDim_inf_ker_add_map d C]) ?_
  let L (j) := mul R α (S.reduce (S.axes Qbar (S.units n - v) j)) ∘ₗ π (Finset.univ.erase j)
  have maps (j) : C.map (L j) ≤ P.sol (S.units n) g' := Submodule.map_le_iff_le_comap.2 fun r m =>
    mul_mem_sol (f := S.reduce _) (m _ trivial) ⟨_, S.axes_mem Qbar (S.units n - v) j, rfl⟩ fun i => by have := a i; simp [le i, -cast_units]; linarith
  refine .trans (b := exc C (⨅ j ∈ Finset.univ, (multiples n P g h).comap (L j))) (sub_le_sub_left (realModuleDim_mono (le_inf inf_le_left fun r m => ?_)) _)
    ((excess_iInf_le₂ ..).trans ((Finset.sum_le_sum fun j _ => excess_map_eq_excess_comap.ge.trans (excess_mono₄ (maps j) le_rfl)).trans (by simp)))
  show Problem.koszul S R α _ r .univ ∈ multiples ..
  rw [koszul_eq, Jets.kos_apply]
  refine sum_mem fun j t => zsmul_mem (map_multiples (f := S.reduce _) ⟨_, S.axes_mem Qbar v j, rfl⟩ b ⟨_, (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m.2 j) t, ?_⟩) _
  rw [show axis S n j = S.reduce (S.axes Qbar v j) * S.reduce (S.axes Qbar (S.units n - v) j) by
    simp [axis, axes, ← Finset.prod_mul_distrib, ← pow_add, Nat.add_sub_cancel' (le _)], map_mul]; rfl

omit [Algebra Qbar R] in
theorem triangular {V V' : Type} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] {r} (D : Fin r → V →ₗ[R] V') (A : Submodule R V) [FinDim R A] {c : ℝ}
    (h : ∀ p, c ≤ rdim R ((A ⊓ ⨅ q < p, (D q).ker).map (D p))) : r * c ≤ exc A (⨅ p, (D p).ker) := by
  let f (k : ℕ) := rdim R ↥(A ⊓ ⨅ q : Fin r, ⨅ (_ : q < k), (D q).ker)
  rw [show exc A _ = f 0 - f r from congrArg₂ (fun A B : Submodule R V => rdim R A - rdim R B) (by simp) (by simp), ← Finset.sum_range_sub', Finset.sum_range]
  refine le_of_eq_of_le (by simp) (Finset.sum_le_sum fun p _ => (h p).trans_eq ?_)
  exact exc_ker_eq_rdim_map.symm.trans (congrArg (fun B : Submodule R V => f p - rdim R B) (by ext; simp only [Submodule.mem_inf, Submodule.mem_iInf]; grind))

end Omega

namespace Germs
open Omega
variable {γ : Germs F R} {W : Problem S F α} {a₀ a : ℕ} {b : S.ι → ℝ} {w : ℝ}

theorem RegularFrom.generates (h : γ.RegularFrom a₀ W) (high : ∀ k, (a₀ + (S.width + 1) : ℝ) ≤ b k) (k : S.ι → ℕ) : ∀ ε > 0, ∀ᶠ s in atTop, ∀ᶠ i in γ.filter,
    letI P := (W.part s).map (γ.rise i)
    exc (P.sol (γ.un S i) fun j => γ.round b i j + k j * γ.un S i j) (multiples (γ.n i) P (γ.round b i) fun j => k j * γ.un S i j) ≤ ε * S.volume (γ.n i) := by
  induction k using WellFoundedLT.induction with | _ k ih
  intro ε pos
  by_cases! z : ∀ j, k j = 0
  · exact .of_forall fun s => .of_forall fun i => (excess_eq_zero_of_le₂ fun v m => by
      simp only [z, Nat.cast_zero, zero_mul, add_zero] at m ⊢; simpa using mem_multiples (f := 1) (h := fun _ => 0) (S.var Qbar).one_mem m).trans_le (by positivity)
  obtain ⟨j, ne⟩ := z
  obtain ⟨k, rfl⟩ := exists_add_of_le (show Pi.single j 1 ≤ k from fun i => by by_cases e : i = j <;> simp [e]; omega)
  have lt : k < Pi.single j 1 + k := lt_add_of_pos_left _ (by simp)
  have one (i) : (Pi.single j 1 : _ → ℕ) i ≤ 1 := by by_cases e : i = j <;> simp [e]
  generalize (Pi.single j 1 : _ → ℕ) = e at *
  let c (j) := b j + (k j + e j - (S.width + 1) : ℤ)
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt pos (S.width + 2)
  filter_upwards [ih k lt η p, (γ.tendsto_defect_part W c).eventually_lt_const
    ((h.2 c fun j => by simp only [c]; push_cast; linarith [high j, (k j).cast_nonneg (α := ℝ), (e j).cast_nonneg (α := ℝ)]).trans_lt p)] with s ih lt
  filter_upwards [ih, (γ.tendsto_rise (Problem.tame_homology c) (W.part_finite s)).eventually_le_const lt] with i ih le
  rw [div_le_iff₀ (γ.volume_pos S i)] at le
  rw [show (fun j => γ.round b i j + (e + k) j * γ.un S i j) = fun j => γ.round b i j + k j * γ.un S i j + (e j * γ.un S i j : ℕ) from funext fun _ => by simp [-cast_units]; ring]
  refine (exc_multiples_le_homology_add (fun j => mul_le_of_le_one_left' (one j)) (fun j => ?_) fun j => ?_).trans
    ((add_le_add le (mul_le_mul_of_nonneg_left ih (by positivity))).trans (by grw [← small.le]; linarith))
  · simp only [c, add_mul (b j), ← Int.cast_natCast (R := ℝ) (γ.un S i j), ← Int.cast_mul, Int.ceil_add_intCast, round]; simp [-cast_units]; ring
  · simp [add_mul, -cast_units]

theorem RegularFrom.exists_multiples (h : γ.RegularFrom a₀ W) (ha : a₀ + S.room ≤ a) (hb : ∀ k, 1 ≤ b k) (lt : w < γ.dim W (b · + a)) : ∃ η > (0 : ℝ), ∀ᶠ s in atTop, ∀ᶠ i in γ.filter,
    ∀ e : S.ι → ℤ, (∀ k, (e k : ℝ) ≤ if S.moving k then η * γ.n i else 0) →
      w * S.volume (γ.n i) ≤ rdim R (multiples (γ.n i) ((W.part s).map (γ.rise i)) (S.degree (γ.n i) a - e) (γ.round b i - e)) := by
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (3 + 2 * (S.width + 1))
  obtain ⟨t, up⟩ := ((γ.tendsto_dim_part W (b · + a)).eventually_lt_const (lt_add_of_pos_right _ pos)).exists
  have := (W.part_finite t).fintype
  obtain ⟨ρ, p, near⟩ := Problem.exists_near (R := R) (α := α) (a := (b · + a)) (fun w : W.part t => w.1.1) (fun k _ => by have := hb k; positivity) pos
  obtain ⟨η, ep, x, y⟩ : ∃ η > (0 : ℝ), 2 * η ≤ ρ ∧ 2 * η ≤ 1 := ⟨min ρ 1 / 2, by grind⟩
  let k (j) := ⌈b j⌉₊ + 1
  let c (j) := b j + a - (if S.moving j then 2 * η else 0) - k j
  have bounds (j) : a - 3 ≤ c j ∧ c j ≤ a - 1 := by
    have := Nat.le_ceil (b j); have := Nat.ceil_lt_add_one (zero_le_one.trans (hb j)); simp only [c, k]; push_cast; split_ifs <;> constructor <;> linarith
  have room : (a₀ + (S.width + 4) : ℝ) ≤ a := mod_cast by have := (room_spec S).1; omega
  refine ⟨η, ep, ?_⟩
  filter_upwards [h.generates (b := c) (fun j => by linarith [bounds j]) k ε pos, eventually_ge_atTop t] with s gen sub
  have lim (s) := γ.tendsto_rise (Problem.tame_size (b · + a)) (W.part_finite s)
  have low (s) := (lim s).eventually_const_le ((sub_lt_self _ pos).trans_le (γ.dim_anti (W.part_subset s)))
  filter_upwards [gen, γ.tendsto.eventually (near.and ((tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop 1)),
    (lim t).eventually_le_const up, low t, low s] with i gen ⟨near, large⟩ up lt ls e small'
  rw [div_le_iff₀ (γ.volume_pos S i)] at up; rw [le_div_iff₀ (γ.volume_pos S i)] at lt ls
  let g (j) := γ.round c i j + k j * γ.un S i j
  have np := (γ.n i).cast_nonneg (α := ℝ)
  have eg (j) : g j = ⌈(b j + a - if S.moving j then 2 * η else 0) * γ.un S i j⌉ := (Int.ceil_add_intCast ..).symm.trans (by simp [c, sub_mul, -cast_units])
  have bound (j) : (e j : ℝ) ≤ γ.un S i j ∧ 2 * e j ≤ (if S.moving j then 2 * η else 0) * γ.un S i j := by
    have := small' j; simp only [un, units]; split_ifs at * <;> push_cast <;> constructor <;> nlinarith
  specialize near (·.1.1) g (γ.rise i ∘ ·.1.2) (fun _ _ => List.forall₂_same.2 (by grind)) fun j => by
    rw [eg, un, units]; split_ifs
    · have := Int.le_ceil ((b j + a - 2 * η) * γ.n i); have := Int.ceil_lt_add_one ((b j + a - 2 * η) * γ.n i); rw [abs_le]; constructor <;> nlinarith
    · simp
  rw [show (Set.range fun w : W.part t => (w.1.1, γ.rise i ∘ w.1.2) : Problem S R α) = (W.part t).map (γ.rise i) from (Set.image_eq_range (Prod.map id (γ.rise i ∘ ·)) _).symm, ← S.cast_volume] at near
  have one := excess_sol_le_of_degree_le (P := (W.part t).map (γ.rise i)) (Q := (W.part s).map (γ.rise i)) (u := γ.un S i) (g := g) (h := γ.round (b · + a) i) fun j => by
    rw [eg, round]; gcongr; split_ifs <;> linarith
  have anti (g) := Problem.sol_anti (u := γ.un S i) (g := g) (show (W.part t).map (γ.rise i) ⊆ (W.part s).map (γ.rise i) from Set.image_mono (W.part_mono sub))
  rw [excess_of_ge₃ (anti _), excess_of_ge₃ (anti _)] at one
  obtain ⟨v, ev⟩ : ∃ v : S.ι → ℕ, ∀ j, g j + v j = S.degree (γ.n i) a j - e j + (γ.round b i j - e j) := Classical.skolem.1 fun j => Int.le.dest <| by
    rw [eg, Int.ceil_le]; have := Int.le_ceil (b j * γ.un S i j); simp [-cast_units, -ite_mul]; linarith [bound j]
  have two := realModuleDim_mono ((map_multiples (n := γ.n i) (P := (W.part s).map (γ.rise i)) (g := γ.round c i) (h := fun j => k j * γ.un S i j) (toric_mem (u := v) (ν := Pi.single 0 1))
    fun _ => rfl).trans (multiples_le (g' := S.degree (γ.n i) a - e) (h' := γ.round b i - e) (fun j => Int.ceil_le.2 (by grw [(bounds j).2]; simp [-cast_units]; linarith [bound j]))
      (fun j => sub_nonneg.2 (Int.cast_le.1 ((bound j).1.trans ((le_mul_of_one_le_left (Nat.cast_nonneg _) (hb j)).trans (Int.le_ceil _)))))
      (funext fun j => .trans (by simp [g, -cast_units]; ring) (ev j))))
  rw [realDim_map_eq₂ fun _ _ z => funext fun a => eq_zero_of_toric (congrFun z a)] at two
  linear_combination two + (rdim_le_add_excess₂ _).trans (add_le_add_right gen _) + one + (abs_le.1 near).1 + lt + (S.width + 1 : ℝ) * (up + ls) + (S.volume (γ.n i) : ℝ) * small.le

variable (γ W a b w) in
def Lower (δ : ℝ) : Prop := ∀ d : δ ∈ Set.Ioc 0 1, ∀ V ⊆ W, V.Finite → ∀ᶠ i in γ.filter, ∀ (A : Submodule R (BivariateModule S R α)) [FinDim R A],
  (∀ z, (∀ k, z k ∈ (Submodule.map₂ (TensorProduct.mk ..) (S.sections (γ.round (b · + a) i)) (S.sections (γ.round (fun _ => a) i))).baseChange R) →
    Side a (Problem.map (γ.rise i) V) z (twoSided (γ.un S i)) → z ∈ A) →
      (size S (γ.pos i) d).rank * (w * S.volume (γ.n i)) ≤ exc A (.pi .univ fun _ => ((S.thick (γ.n i) δ).restrictScalars Qbar).baseChange R)

theorem RegularFrom.eventually_lower (h : γ.RegularFrom a₀ W) (ha : a₀ + S.room ≤ a) (hb : ∀ k, 1 ≤ b k) (lt : w < γ.dim W (b · + a)) : ∀ᶠ δ in 𝓝 0, γ.Lower W a b w δ := by
  obtain ⟨η, p, key⟩ := h.exists_multiples ha hb lt
  filter_upwards [((continuous_const_mul (poles S : ℝ)).tendsto' 0 0 (mul_zero _)).eventually_le_const p] with δ small d V sub fin
  obtain ⟨s, key, all⟩ := (key.and (Problem.eventually_subset_part fin sub)).exists
  filter_upwards [key] with i key A _ mem
  obtain ⟨D, ζ, kills, -, -, deg, tri⟩ := exists_taylor (S := S) (γ.pos i) d
  specialize key (fun k => poles S * ((size S (γ.pos i) d).t k - 1 : ℕ)) fun k => by
    grw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, size_le]; split_ifs; exacts [by grw [← mul_assoc, small], by simp]
  generalize (fun k => (poles S * ((size S (γ.pos i) d).t k - 1 : ℕ) : ℤ)) = e at key deg
  let L (p) := ((linear (D p)).baseChange R).compLeft α
  refine (triangular L A fun p => key.trans ?_).trans (excess_mono₄ le_rfl (le_iInf fun p z m => funext fun k => ?_)); swap
  · simpa using (mem_baseChange (A := ⊥) (v := L p z k)).2 fun l => (slice_baseChange ..).trans
      (Jets.FirstVariableOperator.Kills.iSup (fun i r m => kills p i r (Ideal.pow_right_mono (Jets.diag_le_affine _ i) _ m)) _ (mem_baseChange.1 (m k trivial) l))
  obtain ⟨u, reg, diag⟩ := tri p
  let y := S.toric (γ.un S i) (Pi.single 0 a)
  rw [← realDim_map_eq₂ (g := mul R α u ∘ₗ mul R α y) fun v _ z => funext fun k => eq_zero_of_toric (u := γ.un S i) (ν := Pi.single 0 a) <| by
    simpa using (mem_baseChange (A := ⊥) (v := v k * 1 ⊗ₜ y)).2 fun l => reg.2 _ (by rw [← slice_mul]; exact (congrArg _ (congrFun z k)).trans (map_zero _))]
  refine realModuleDim_mono (Submodule.map_le_iff_le_comap.2 (iSup₂_le fun f df => Submodule.map_le_iff_le_comap.2 fun v m => ?_))
  let φ := LinearMap.mulLeft Qbar (ζ p) ∘ₗ TensorProduct.mk Qbar _ S.Ring (y * f)
  have eval (q x) : linear (D q) (φ x) = x * linear (D q) (ζ p * (y * f) ⊗ₜ 1) := linear_mul ..
  replace eval (q) : L q (φ.baseChange R <| v ·) = mul R α (linear (D q) (ζ p * (y * f) ⊗ₜ 1)) v := funext fun k => by
    simp only [L, LinearMap.compLeft_apply, Function.comp, mul_apply]; induction v k with | tmul => simp [eval] | add _ _ a b => simp only [map_add, add_mul, a, b]
  obtain ⟨dv, sol⟩ := Problem.mem_sol.1 m
  refine ⟨(φ.baseChange R <| v ·), ⟨mem _ (fun k => mem_baseChange.2 fun l => ?_) ⟨fun c k => mem_baseChange.2 fun l => ?_, fun j k => mem_baseChange.2 fun l => ?_⟩,
    (Submodule.mem_iInf _).2 fun q => (Submodule.mem_iInf _).2 fun l => (eval q).trans (let ⟨_, _, e⟩ := tri q; by simp [e p l.le, l.ne])⟩,
    (eval p).trans (by rw [diag p le_rfl]; simp)⟩
  · rw [slice_baseChange, round_add, show γ.round (fun _ => a) i = _ from γ.round_int a i]
    show ζ p * (y * f) ⊗ₜ[Qbar] slice l (v k) ∈ _
    refine prod_induction (deg p) (by simp) (fun x z p q => ?_) fun _ _ a b => by rw [add_mul]; exact add_mem a b
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact Submodule.apply_mem_map₂ (TensorProduct.mk ..)
      (mul_mem_sections p (mul_mem_sections (toric_mem (u := γ.un S i) (ν := Pi.single 0 a)) df fun _ => rfl) fun _ => by simp [-cast_units]; ring)
      (mul_mem_sections q (mem_baseChange.1 (dv k) l) fun _ => by simp [-cast_units])
  · simp only [← baseChange_mul, ← map_sum (φ.baseChange R), slice_baseChange]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (a := 1 ⊗ₜ _) ⟨(y * f) ⊗ₜ 1, by simp [-map_sum]⟩
      (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (mem_baseChange.1 (sol c (Set.image_mono all k)) l))))
  · rw [slice_baseChange]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (a := y ⊗ₜ 1) ⟨f ⊗ₜ slice l (v k), by simp⟩ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _
      (show y ∈ Omega.ideal (γ.n i) (corner S a j) by
         convert axes_mem_corner (γ.pos i) (v := (a * γ.un S i ·)) (c := a) j (by norm_cast; simp only [Nat.ceil_natCast, le_rfl])
         simp [y, toric, Pi.single_apply, axes, pow_mul', Finset.prod_pow]))))

end Germs
end GaussianVarieties
