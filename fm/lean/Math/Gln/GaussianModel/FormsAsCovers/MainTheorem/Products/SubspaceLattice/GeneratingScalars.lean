import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RealLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.TotalModuleExactness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Thickness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.NoCommonZero
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Tests.Filtration
open Summit.Model.Over (mul IsRegular)
open Transport (fixed)
open Whole (diff diff_apply exact_of_noZero)

variable {P κ κ' : Type} [Divisors P] {d n₀ : ℕ} {X : Summit.Model P d} (Y : X.Over) {H : (convex P).Convex} {D U V v v' δ δ' : P → ℝ} [Fintype κ] [Fintype κ']

theorem conv (h : IsConvex U) (e : V = U := by (try simp) <;> module) : IsConvex V := e ▸ h

variable {Y} in
theorem sec_of {s} (h : s ∈ Y.all.sec U) (e : V = U := by (try simp) <;> module) : s ∈ Y.all.sec V := e ▸ h

def unit (φ : X.E n₀) : Subring.center Y.Ring := ⟨fixed Y ((X.chart n₀).x φ), Subring.mem_center_iff.2 fun s => funext fun n =>
  ((Y.variety n₀).commute_unit φ (s n)).symm⟩

theorem unit_add (φ ψ : X.E n₀) : unit Y (φ + ψ) = unit Y φ * unit Y ψ := Subtype.ext (funext fun _ => by simp [unit, fixed, AddChar.map_add_eq_mul])

@[simp] theorem unit_zero : unit Y (0 : X.E n₀) = 1 := Subtype.ext (funext fun _ => by simp [unit, fixed])

theorem unit_mem {φ : X.E n₀} (h : ∀ p, X.val n₀ p φ ≤ D p) : (unit Y φ).1 ∈ Y.all.sec D :=
  Y.sec_le h (Model.Over.mem_of_chart (Q := fun G => G φ) (by fun_prop) ((Y.variety n₀).unit_mem fun _ => le_rfl))

structure Divides (z : κ → Subring.center Y.Ring) (v δ : P → ℝ) : Prop where
  mem (j) : (z j).1 ∈ Y.all.sec v
  out ⦃D : P → ℝ⦄ : IsConvex D → ∀ s ∈ Y.all.sec (D + δ + v), ∃ b : κ → Y.Ring, (∀ j, b j ∈ Y.all.sec (D + δ)) ∧ ∑ j, z j * b j = s

theorem divides_one (δ) : Divides Y (fun _ : Unit => 1) 0 δ := ⟨fun _ => Y.all.one le_rfl, fun _ _ s m => ⟨fun _ => s, fun _ => by simpa using m, by simp⟩⟩

variable {Y} {z : κ → Subring.center Y.Ring}

theorem Divides.mono (h : Divides Y z v δ) (c : IsConvex (δ' - δ)) : Divides Y z v δ' :=
  ⟨h.mem, fun _ k => by simpa only [add_add_sub_cancel, add_assoc, sub_add_cancel] using h.out (Divisors.add_mem k c)⟩

theorem Divides.mul {z' : κ' → Subring.center Y.Ring} (h : Divides Y z v δ) (k : Divides Y z' v' δ) (c : IsConvex v') :
    Divides Y (fun j : κ × κ' => z j.1 * z' j.2) (v + v') δ := ⟨fun _ => Y.all.mul (h.mem _) (k.mem _), fun _ l s m => by
  obtain ⟨b, n, rfl⟩ := h.out (Divisors.add_mem l c) s (sec_of m)
  choose a m e using fun j => k.out l (b j) (sec_of (n j))
  exact ⟨fun j => a j.1 j.2, fun _ => m .., by simp [Fintype.sum_prod_type, ← e, mul_sum, mul_assoc]⟩⟩

variable (Y)

theorem exists_divides (c : IsConvex v) : ∃ z : Fin (d + 1) → _, Divides Y z v (d • v) := by
  obtain ⟨z, h, m, -⟩ := Y.all.params c
  refine ⟨z, m, fun D k s m => ?_⟩
  obtain ⟨b, m, e⟩ := Model.exists_sum_of_koszul (N := fun j => Y.all.sec (D + j • v)) (s := s) (sec_of m (by module)) fun _ => Model.Over.koszul_of_isChart h k
  exact ⟨b, m, e ▸ sum_congr rfl fun j _ => (Subring.mem_center_iff.1 (z j).2 _).symm⟩

theorem skoda_two (c : IsConvex D) (u : IsConvex U) (v : IsConvex V) : letI θ : ℝ := (d + 1)⁻¹
    Y.all.sec (D + U ⊔ V) ≤ Y.all.sec (D + (1 - θ) • (U ⊔ V) + θ • U) ⊔ Y.all.sec (D + (1 - θ) • (U ⊔ V) + θ • V) := fun s m => by
  have p : (0 : ℝ) ≤ (d + 1 : ℝ)⁻¹ := by positivity
  have e : (d + 1 : ℝ)⁻¹ • (D + U) ⊔ (d + 1 : ℝ)⁻¹ • (D + V) = (d + 1 : ℝ)⁻¹ • (D + U ⊔ V) := funext fun _ => by
    simp only [Pi.sup_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← mul_max_of_nonneg _ _ p, max_add_add_left]
  obtain ⟨a, ma, b, mb, f, -, rfl⟩ := Y.all.skoda (Divisors.smul_mem p (Divisors.add_mem c u)) (Divisors.smul_mem p (Divisors.add_mem c v))
    (sec_of m (by rw [e]; match_scalars <;> field_simp))
  rw [e] at ma mb
  exact AddSubgroup.mem_sup.2 ⟨a, sec_of ma (by match_scalars <;> field_simp <;> ring), b, sec_of mb (by match_scalars <;> field_simp <;> ring),
    by simp [IsWhole.zero]⟩

omit [Fintype κ] in
theorem skoda {s : Finset κ} (h : s.Nonempty) {U : κ → P → ℝ} (u : ∀ j, IsConvex (U j)) (c : IsConvex D) {t θ : ℝ} (p : 0 ≤ θ) (l : (d + 1) ^ #s * θ ≤ t) :
    Y.all.sec (D + t • s.sup' h U) ≤ ⨆ j, Y.all.sec (D + (t - θ) • s.sup' h U + θ • U j) := by
  have one (n) : θ ≤ (d + 1) ^ n * θ := le_mul_of_one_le_left p (one_le_pow₀ (by simp))
  induction h using Finset.Nonempty.cons_induction generalizing D t with
  | singleton j => exact le_iSup_of_le j fun _ m => sec_of m
  | cons j s n h ih =>
    have z : 0 ≤ t := p.trans ((one _).trans l)
    have v : IsConvex (s.sup' h U) := sup'_induction (p := IsConvex) _ _ (fun _ a _ b => Divisors.sup_mem a b) fun j _ => u j
    replace l : (d + 1) ^ #s * θ ≤ (d + 1 : ℝ)⁻¹ * t := by rwa [le_inv_mul_iff₀ (by positivity), ← mul_assoc, ← pow_succ', ← card_cons n]
    have e : t • U j ⊔ t • s.sup' h U = t • (U j ⊔ s.sup' h U) := funext fun _ => (mul_max_of_nonneg _ _ z).symm
    have k := skoda_two Y c (Divisors.smul_mem z (u j)) (Divisors.smul_mem z v)
    simp only [e, smul_smul] at k
    rw [sup'_cons h]
    refine k.trans (sup_le (le_iSup_of_le j (Y.sec_le fun q => ?_)) ((ih (Divisors.add_mem c (Divisors.smul_mem
      (mul_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (by simp))) z) (Divisors.sup_mem (u j) v))) l).trans (iSup_mono fun i => Y.sec_le fun q => ?_))) <;>
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sup_apply, smul_eq_mul]
    · nlinarith [le_max_left (U j q) (s.sup' h U q), (one _).trans l]
    · nlinarith [le_max_right (U j q) (s.sup' h U q), (one _).trans l]

theorem divides_units [Nonempty κ] {φ : κ → X.E n₀} (h : ∀ p, IsGreatest (.range fun j => X.val n₀ p (φ j)) (v p)) :
    Divides Y (unit Y <| φ ·) v ((d + 1 : ℝ) ^ Fintype.card κ • v) := ⟨fun j => unit_mem Y fun p => (h p).2 ⟨j, rfl⟩, fun D c s m => by
  classical
  have e : univ.sup' univ_nonempty (fun j p => X.val n₀ p (φ j)) = v := funext fun p => by
    obtain ⟨j, e⟩ := (h p).1
    rw [Finset.sup'_apply]; exact le_antisymm (sup'_le _ _ fun j _ => (h p).2 ⟨j, rfl⟩) (le_sup'_of_le _ (mem_univ j) e.ge)
  have k := skoda Y univ_nonempty (fun j => Divisors.unit_mem (X.unit n₀ (φ j))) c zero_le_one (t := (d + 1) ^ Fintype.card κ + 1) (by simp)
  rw [e] at k
  refine AddSubgroup.iSup_induction _ (C := fun s => ∃ b : κ → Y.Ring, (∀ j, b j ∈ _) ∧ ∑ j, unit Y (φ j) * b j = s) (k (sec_of m)) (fun j s m => ?_)
    ⟨0, fun _ => zero_mem _, by simp⟩ fun _ _ ⟨a, m, e⟩ ⟨b, n, f⟩ => ⟨a + b, fun j => add_mem (m j) (n j), by simp [mul_add, sum_add_distrib, e, f]⟩
  refine ⟨Pi.single j (unit Y (-φ j) * s), fun i => ?_, ?_⟩
  · obtain rfl | n := eq_or_ne i j
    · rw [Pi.single_eq_same]; exact sec_of (Y.all.mul (unit_mem Y (D := -fun p => X.val n₀ p (φ i)) (by simp)) m)
    · simp [n]
  · rw [sum_eq_single j (by simp +contextual) (by simp), Pi.single_eq_same, ← mul_assoc, ← Subring.coe_mul, ← unit_add]; simp⟩

variable {Y} {M : Y.Mod H} {a b f : Deg H}

theorem dim_eq (a) : Model.dim M a = xs (⊤ : Submodule Y.Cᵐᵒᵖ (M.obj a)) ⊥ := by rw [← Model.reach_one]; simp [xs, Model.reach, of_one]

theorem Divides.noZero {δ : Deg H} (h : Divides Y z f δ) : (Y.all.axes H).NoZero (.range fun j => (Y.all.cen f (z j)).1) := fun i => by
  obtain ⟨n, c⟩ := (Tests.Space.eventually_convex (-(δ + f))).exists
  have m : (Y.all.axes H).x i ^ n ∈ Y.all.deg H (n • (convex P).polar H) := SetLike.pow_mem_graded _ ((Y.all.axes H).mem i)
  obtain ⟨b, k, e⟩ := h.out c _ (sec_of (value_mem m))
  replace k j : b j ∈ Y.all.sec ↑(n • (convex P).polar H - f) := sec_of (k j)
  refine ⟨n, ?_⟩
  rw [← of_value m, ← e, of_sum fun j _ => sec_of (Y.all.mul (h.mem j) (k j))]
  refine sum_mem fun j _ => ?_
  rw [← Subring.mem_center_iff.1 (z j).2, of_mul (k j) (h.mem j) (sub_add_cancel ..)]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem Divides.exact [LinearOrder κ] {δ : Deg H} (h : Divides Y z f δ) (reg : IsRegular M) (c : IsConvex a.1) (k : IsConvex f.1) :
    Function.Exact (diff M (Y.all.cen f <| z ·) f a) (diff M (Y.all.cen f <| z ·) f a) :=
  exact_of_noZero (Δ := {a : Deg H | IsConvex a.1}) (fun _ => of_mem ..) h.noZero
    (fun _ c n => ⟨Divisors.add_mem c ((convex P).Convex.nsmul_mem k n), Divisors.add_mem c (nsmul_mem H.2 n)⟩) reg c

theorem Divides.spans {r} {z : Fin (r + 1) → _} {δ : Deg H} (h : Divides Y z f δ) (reg : IsRegular M) (c : IsConvex (a - r • f).1) (k : IsConvex f.1) (e : a + f = b) :
    ⨆ j, (M.act a b (Y.all.of f (z j))).hom.range = ⊤ := by
  obtain rfl : a - r • f + #(univ : Finset (Fin (r + 1))) • f = b := by simp [← e, succ_nsmul]; abel
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨w, q⟩ := (h.exact reg c k (Pi.single univ v)).1 (funext fun U => by
    rw [diff_apply]; exact sum_eq_zero fun i _ => by simp [Pi.single_eq_of_ne (ne_of_mem_of_not_mem' (mem_univ i) (notMem_erase i U)).symm])
  replace q := congrFun q univ
  rw [diff_apply, Pi.single_eq_same] at q
  have key {a'} (e : a' = a) (j b w) : M.act a' b (Y.all.of f (z j)) w ∈ (M.act a b (Y.all.of f (z j))).hom.range := by cases e; exact ⟨w, rfl⟩
  exact q ▸ sum_mem fun j _ => zsmul_mem (Submodule.mem_iSup_of_mem j (key (by simp) ..)) _

variable [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] (reg : IsRegular M) {N : ∀ a, Submodule Y.Cᵐᵒᵖ (M.obj a)}
include reg

theorem Divides.pencil {z : Fin 2 → _} {δ : Deg H} (h : Divides Y z f δ) (c : IsConvex a.1) (k : IsConvex f.1) :
    Model.dim M a + Model.dim M (a + f + f) = 2 * Model.dim M (a + f) := by
  have ex := (Whole.isKoszul_iff fun _ => of_mem ..).2 (h.exact reg c k)
  let x j a b := (M.act a b (Y.all.of f (z j))).hom
  have e j a v := Whole.smul_of (M := M) (a := a) (of_mem (F := Y.all) f (z j)) rfl v
  have inj := Model.injective_of_noZero (b := a + f) (reg.ray c) (fun j => (add_sub_cancel_left a f).symm ▸ of_mem ..) h.noZero
  let u : (Fin 2 → M.obj (a + f)) →ₗ[Y.Cᵐᵒᵖ] M.obj (a + f + f) := x 0 _ _ ∘ₗ .proj (φ := fun _ => M.obj (a + f)) 1 - x 1 _ _ ∘ₗ .proj (φ := fun _ => M.obj (a + f)) 0
  have onto : u.range = ⊤ := top_unique <| (h.spans reg (a := a + f) (by simpa) k rfl).ge.trans <| iSup_le <| Fin.forall_fin_two.2
    ⟨fun _ ⟨v, e⟩ => ⟨![0, v], by simp [u, x, ← e]⟩, fun _ ⟨v, e⟩ => ⟨![-v, 0], by simp [u, x, ← e]⟩⟩
  have all : ∀ T : Finset (Fin 2), T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1} := by decide
  have mid : u.ker = (LinearMap.pi fun j => x j a (a + f)).range := by
    refine le_antisymm (fun v m => ?_) fun _ ⟨v, e⟩ => e ▸ sub_eq_zero.2 ((Shifted.central M f (Y.all.cen f (z 0))).comm rfl rfl _ v)
    obtain ⟨b, n, q⟩ := ex (fun T => if T = {0} then Whole.of M _ (v 0) else if T = {1} then Whole.of M _ (v 1) else 0)
      (fun T => by split_ifs with p p <;> [(rw [p, card_singleton, one_nsmul]; exact ⟨_, rfl⟩); (rw [p, card_singleton, one_nsmul]; exact ⟨_, rfl⟩); exact zero_mem _])
      (funext fun T => by
        obtain rfl | rfl | rfl | rfl := all T <;> simp +decide [Koszul.d_apply, Koszul.sign]
        exact add_neg_eq_zero.2 ((e ..).trans ((congrArg _ (sub_eq_zero.1 (by exact m))).trans (e ..).symm)))
    obtain ⟨w, n⟩ : b ∅ ∈ Whole.rows M a := by convert n ∅; simp
    refine ⟨w, funext fun j => Whole.of_injective ((e ..).symm.trans ?_)⟩
    fin_cases j
    exacts [by simpa [Koszul.d_apply, Koszul.sign, n] using! congrFun q {0}, by simpa [Koszul.d_apply, Koszul.sign, n] using! congrFun q {1}]
  have := relLength_index u
  rw [mid, onto, relLength_eq_zero_of_le le_rfl, ← Submodule.map_top, relLength_map_left, Submodule.comap_bot, LinearMap.ker_eq_bot.2 (by exact inj)] at this
  have p := relLength_pi₂ (fun _ : Fin 2 => (⊤ : Submodule Y.Cᵐᵒᵖ (M.obj (a + f)))) fun _ => ⊥
  simp only [Submodule.pi_top, Submodule.pi_univ_bot, Fin.sum_univ_two] at p
  simp only [dim_eq]; linarith

variable (inv : ∀ a b x, (∀ y, Commute x y) → N a ≤ (N b).comap (M.act a b x).hom)
include inv

theorem relLength_bot_le_succ_mul (c : IsConvex a.1) (k : IsConvex (b - a).1) : xs (N a) ⊥ ≤ (d + 1) * xs (N b) ⊥ := by
  obtain ⟨y, e, z⟩ := (Y.all.cox H).sections (g := b - a) k
  have inj := Model.injective_of_noZero (reg.ray c) (fun j => e j ▸ (y j).mem) z
  rw [← LinearMap.ker_eq_bot.2 inj, LinearMap.ker, ← relLength_map_left]
  refine (relLength_mono₂ (A' := .pi .univ fun _ => N b) (B' := .pi .univ fun _ => ⊥) (Submodule.map_le_iff_le_comap.2 fun _ m j _ => inv _ _ _ (y j).central m)
    Submodule.pi_univ_bot.le).trans_eq ?_
  simp [relLength_pi₂, -Submodule.pi_univ_bot]

theorem relLength_top_le_pow_mul {m : ℕ} (p : 0 < m) (c : IsConvex (m • a - d • (b - a)).1) (k : IsConvex (b - a).1) : xs ⊤ (N b) ≤ (d + 1) ^ m * xs ⊤ (N a) := by
  obtain ⟨f, rfl⟩ : ∃ f : Deg H, a + m • f = b := ⟨(m : ℝ)⁻¹ • (b - a), by match_scalars <;> field_simp; ring⟩
  have q : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
  replace k : IsConvex f.1 := conv (Divisors.smul_mem q k) (by push_cast; match_scalars <;> field_simp; ring)
  replace c : IsConvex (a - d • f).1 := conv (Divisors.smul_mem q c) (by push_cast; match_scalars <;> field_simp; ring)
  obtain ⟨z, h⟩ := exists_divides Y k
  clear p q
  induction m with
  | zero => rw [zero_smul, add_zero]; simp
  | succ m ih =>
    rw [← h.spans (δ := d • f) reg (a := a + m • f) (conv (Divisors.add_mem c ((convex P).Convex.nsmul_mem k m)) (by push_cast; module)) k (by module), pow_succ', mul_assoc]
    refine (relLength_iSup_le_sum ..).trans ((sum_le_card_nsmul _ _ _ fun j _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]))
    rw [← Submodule.map_top, relLength_map_left]; exact (relLength_mono₂ le_rfl (inv _ _ _ fun y => (Subring.mem_center_iff.1 (Y.all.cen f (z j)).2 y).symm)).trans ih

end FormsAsCovers.Summit.Products.Lat
