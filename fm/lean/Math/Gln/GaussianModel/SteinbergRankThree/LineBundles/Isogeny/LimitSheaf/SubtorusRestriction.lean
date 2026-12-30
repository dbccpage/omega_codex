import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.MixtureModule
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.PieceSelection.SubtorusInvariants
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.SlopeBound
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Twists
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit
open GaussianFoundations GaussianFoundations.Laurent Function Filter Matrix TwistMixture
open Sheaf (Point Affine Subsheaf Algebraic sections through)
open scoped UpperHalfPlane
variable {K : Lin} [Scalars K] [Ranked K] [Complete K] [∀ (ι : Type) [Finite ι], ComplementedLattice (K.Sub ι)] {ν α ι : Type} [Fintype ν] [Fintype α]
  [Fintype ι] {τ : Bool → ℍ} {V : α → Sheaf.Twist τ ν} {Q : Submodule ℚ ℂ} {A : Matrix ν ι ℤ} {U : Subsheaf K ν α}

variable (V Q A) in
structure Slice where
  base : Point ν
  L : α → Bundle τ ι
  M_eq (a) : (L a).M = ((V a).comp ⟨fun _ => A, base⟩).M
  c_eq (a) : (L a).c = ((V a).comp ⟨fun _ => A, base⟩).c
  period (f p) : period (τ f) p ∈ Q

namespace Slice
variable (X : Slice V Q A) {x x' : Bool → ι → ℂ} {f : Bool} {s : ι → ℤ}

def pt : (Bool → ι → ℂ) → Point ν := (⟨fun _ => A, X.base⟩ : Affine ι ν)

theorem pt_along (y) : X.pt (x + along f s y) = X.pt x + Sheaf.ray f (A *ᵥ s) y := Affine.add_ray ..

theorem deg_eq (a) : deg (X.L a) f s = (V a).deg f (A *ᵥ s) := by rw [TwistMixture.deg, X.M_eq]; exact Sheaf.Twist.deg_comp ..

theorem par_eq (a) : par (X.L a) f x s = (V a).par f (A *ᵥ s) (X.pt x) := by rw [par, X.M_eq, X.c_eq]; exact Sheaf.Twist.par_comp ..

def θ (f : Bool) (x : Bool → ι → ℂ) (s : ι → ℤ) (y : ℂ) (a : α) : ℂ := (X.L a).θ (x + along f s y)

theorem θ_ne (y a) : X.θ f x s y a ≠ 0 := (X.L a).ne_zero _

def basis (x : Bool → ι → ℂ) : Module.End (Op K)ᵐᵒᵖ (α → Op K) := times _ fun a => (X.L a).θ x

def fibre (U : Subsheaf K ν α) (x : Bool → ι → ℂ) : Submodule (Op K)ᵐᵒᵖ (α → Op K) := ⨅ _ : Over Q x, (columnsOf (U.at (X.pt x))).comap (X.basis x)

theorem mem_fibre {v} : v ∈ X.fibre U x ↔ (Over Q x → ∀ w, (fun a => (X.L a).θ x • v a w) ∈ U.at (X.pt x)) := by simp [fibre, basis]

theorem realDim_fibre_eq_rk (o : Over Q x) : realDim (X.fibre U x) = rk (U.at (X.pt x)) := by
  rw [fibre, iInf_pos o, realDim_comap_of_injective, LinearMap.range_eq_top.2, top_inf_eq, realDim_columnsOf]
  · exact fun v => ⟨fun a => ((X.L a).θ x)⁻¹ • v a, by simp [basis, Bundle.ne_zero]⟩
  · exact fun _ _ e => funext fun a => smul_right_injective _ ((X.L a).ne_zero x) (congrFun e a)

include X in
theorem exists_points (f) (n : ℕ) : ∃ y : Fin n → ℂ, Apart (τ f) y ∧ ∀ j, y j ∈ Q := by
  refine ⟨fun j => j / n, fun j k ne ⟨p, e⟩ => ne ?_, fun j => by simpa [period_apply, Rat.smul_def] using Q.smul_mem (j / n : ℚ) (X.period f (1, 0))⟩
  have z : (n : ℂ) ≠ 0 := mod_cast j.pos.ne'
  have : (n : ℤ) • p = ((j : ℤ) - k, 0) := period_injective (τ f) <| by rw [map_zsmul, e]; simp [period_apply]; field_simp
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := n) (n := j - k) ⟨p.1, congr($this.1).symm⟩ (by omega)
  omega

def secs (U : Subsheaf K ν α) (f : Bool) (x : Bool → ι → ℂ) (s : ι → ℤ) (d : ℤ) (c : ℂ) : Submodule (Op K)ᵐᵒᵖ (ℂ → α → Op K) :=
  mixture _ _ (τ f) (X.θ f x s) (fun a => deg (X.L a) f s + d) (fun a => par (X.L a) f x s + c) ⊓ .pi .univ fun y => X.fibre U (x + along f s y)

theorem cols_through {β : Type} {y : β → ℂ} (o : Over Q x) (m : ∀ j, y j ∈ Q) (S : Sheaf.FunctionSpace K ℂ α) :
    cols (X.θ f x s) S ⊓ ⨅ j, (X.fibre U (x + along f s (y j))).comap (.proj (y j)) =
      cols (X.θ f x s) (S ⊓ ⨅ j, through (y j) (U.at (X.pt x + Sheaf.ray f (A *ᵥ s) (y j)))) := by
  ext; simp [mem_cols, mem_fibre, over_along o (m _), forall_and, pt_along, θ, forall_comm (α := β)]

variable (V Q A) in
def typical : Filter (Slice V Q A) := (generic (Point ν)).comap base

instance : CountableInterFilter (typical V Q A) := by unfold typical; infer_instance

variable [Countable Q]

theorem eventually {p : Point ν → Prop} (h : ∀ᶠ z in generic _, p z) : ∀ᶠ X in typical V Q A, ∀ {x}, Over Q x → p (X.pt x) := by
  have (x : Bool → ι → Q) : ∀ᶠ X in typical V Q A, p (X.pt (x · ·)) :=
    tendsto_comap.eventually ((tendsto_generic (φ := ((fun f i => ∑ j, A i j * (x f j : ℂ)) + ·)) (by fun_prop) (add_left_surjective _)).eventually h)
  exact (eventually_countable_forall.2 this).mono fun X h x o => h fun f i => ⟨_, o f i⟩

theorem periodic (h : Algebraic V U) : ∀ᶠ X in typical V Q A, ∀ {x x'}, Same τ x x' → X.fibre U x' = X.fibre U x := by
  classical
  filter_upwards [eventually h.periodic] with X h x x' k
  refine add_sub_cancel x x' ▸ same_induction (p := fun a => ∀ x, X.fibre U (x + a) = X.fibre U x) k (fun a b p q x => by rw [← add_assoc, q, p]) (fun f s p x => ?_) x
  have : Same τ x (x + along f s (Isogeny.period (τ f) p)) := by simpa using same_along (s := s) (y := 0) x (by simpa using period_mem (τ := τ f) p)
  ext v; simp only [mem_fibre, over_same X.period this]
  refine forall₂_congr fun o w => ?_
  rw [pt_along, h o, mem_mapC]
  simp [funext_iff, θ_period, deg_eq, par_eq, mul_smul, diagonal_apply]
  simp [← funext_iff]

theorem realDim_sections_eq (h : Algebraic V U) (f) (n : A *ᵥ s ≠ 0) : ∀ᶠ X in typical V Q A, ∀ {x} (d c B), Over Q x →
    realDim (X.secs U f x s d c ⊓ B) = realDim (cols (X.θ f x s) (sections V U f (A *ᵥ s) (X.pt x) d c) ⊓ B) := by
  obtain ⟨G, g, k⟩ := h.dim_apart_le f n
  filter_upwards [eventually g, eventually (Sheaf.sections_top (K := K) V), eventually (Sheaf.sections_le_through V U)] with X g t u x d c B o
  have fin {S : Sheaf.FunctionSpace K ℂ α} (h : Sheaf.IsSpace S) : FinDim (cols (X.θ f x s) S) := .of_dim_le (dim_cols X.θ_ne h).le
  have (U : Subsheaf K ν α) := fin (S := sections V U f (A *ᵥ s) (X.pt x) d c) Sheaf.isSpace_sections
  have e : X.secs U f x s d c = cols (X.θ f x s) (sections V ⊤ f (A *ᵥ s) (X.pt x) d c) ⊓ .pi .univ fun y => X.fibre U (x + along f s y) := by
    simp only [secs, t o, cols_all X.θ_ne, deg_eq, par_eq]
  have l : cols (X.θ f x s) (sections V U f (A *ᵥ s) (X.pt x) d c) ≤ X.secs U f x s d c := e ▸ fun ψ m =>
    ⟨fun w => t o .. ▸ Sheaf.lineSections.le_all (m w), fun y _ => X.mem_fibre.2 fun o w => u o f _ _ y d c (X.pt_along y).symm (m w)⟩
  have : FinDim (X.secs U f x s d c) := e ▸ inferInstance
  have z : realDim (X.secs U f x s d c) ≤ realDim (cols (X.θ f x s) (sections V U f (A *ᵥ s) (X.pt x) d c)) := le_of_forall_pos_le_add fun ε p => by
    obtain ⟨m, k⟩ := k ε p
    obtain ⟨y, a, q⟩ := X.exists_points f (d + m).toNat
    have i := (Sheaf.isSpace_sections (V := V) (U := (⊤ : Subsheaf K ν α)) (f := f) (s := A *ᵥ s) (x := X.pt x) (n := d) (c := c)).inf_through y
    grw [realDim_cols X.θ_ne Sheaf.isSpace_sections, ← k _ (g o) d c _ y a (fun j => X.pt_along _ ▸ g (over_along o (q j))) (by simp),
      ← realDim_cols (X.θ_ne (f := f) (x := x) (s := s)) (i _), ← X.cols_through o q, e]
    exact realDim_mono (inf_le_inf_left _ (le_iInf fun j _ m => m _ trivial))
  have := excess_inf_same_le (X.secs U f x s d c) (cols (X.θ f x s) (sections V U f (A *ᵥ s) (X.pt x) d c)) B
  rw [excess_of_ge l, excess_of_ge (inf_le_inf_right B l)] at this
  linarith [realDim_mono (inf_le_inf_right B l)]

theorem bound {U' : Subsheaf K ν α} (a : Algebraic V U) (b : Algebraic V U') (l : U ≤ U') (f) (n : A *ᵥ s ≠ 0) : ∀ᶠ X in typical V Q A,
    ∀ {x} (d : ℤ) (c) {β : Type} [Fintype β] {y : β → ℂ}, Over Q x → (∀ j, y j ∈ Q) → Apart (τ f) y →
      realDim (X.secs U' f x s d c ⊓ ⨅ j, (X.fibre U (x + along f s (y j))).comap (.proj (y j))) ≤ realDim (X.secs U f x s d c) +
        Sheaf.gain V U U' (.line f fun j => (A *ᵥ s) j) (Fintype.card β - d - 8 * (A *ᵥ s ⬝ᵥ A *ᵥ s : ℤ)) := by
  obtain ⟨G, g, k⟩ := Sheaf.dim_le_gain a b l f n
  filter_upwards [eventually g, realDim_sections_eq a f n, realDim_sections_eq b f n] with X g a b x d c β _ y o q p
  rw [← inf_top_eq (X.secs U ..), a _ _ _ o, b _ _ _ o, inf_top_eq, X.cols_through o q, realDim_cols X.θ_ne Sheaf.isSpace_sections,
    realDim_cols X.θ_ne (Sheaf.isSpace_sections.inf_through ..)]
  exact k _ (g o) d c _ y p fun j => X.pt_along _ ▸ g (over_along o (q j))

theorem riemann (a : Algebraic V U) (f) (n : A *ᵥ s ≠ 0) : ∀ᶠ X in typical V Q A, ∀ {x ε}, Over Q x → 0 < ε → ∀ᶠ d : ℤ in atTop, ∀ c,
    realDim (X.secs U f x s d c) - (d * rk U + Sheaf.degree V U f (A *ᵥ s)) ∈ Set.Icc 0 ε := by
  choose D h using fun k : ℕ => a.dim_le f (A *ᵥ s) k.one_div_pos_of_nat
  filter_upwards [eventually (eventually_countable_forall.2 h), eventually a.le_dim, realDim_sections_eq a f n] with X h l e x ε o p
  obtain ⟨k, p⟩ := exists_nat_one_div_lt p
  filter_upwards [eventually_ge_atTop (D k)] with d g c
  rw [← inf_top_eq (X.secs U ..), e _ _ _ o, inf_top_eq, realDim_cols X.θ_ne Sheaf.isSpace_sections]
  constructor <;> linarith [h o k d g c, l o f (A *ᵥ s) d c]

theorem sections_eq_cols_inf_pi (U : Subsheaf K ν α) (d c) : X.secs U f x s d c =
    cols (X.θ f x s) (Sheaf.allSections K (τ f) (fun a => deg (X.L a) f s + d) fun a => par (X.L a) f x s + c) ⊓
      .pi .univ fun y => X.fibre U (x + along f s y) := by rw [cols_all X.θ_ne, secs]

instance (d c) : FinDim (X.secs U f x s d c) :=
  .of_dim_le ((dim_mono ((X.sections_eq_cols_inf_pi ..).trans_le inf_le_left)).trans (dim_cols X.θ_ne Sheaf.isSpace_allSections).le)

theorem subsheaf_Γ (p d c) : (subsheaf X.L (X.fibre U) p).Γ f x s d c = X.secs U f x s d c := rfl

theorem subsheaf_fibre (p) : (subsheaf X.L (X.fibre U) p).fibre = X.fibre U := rfl

end Slice

open Slice in
theorem nonempty_stage (C : Sheaf.Chain K V) (inj : Injective A.mulVec) (q : (Q : Set ℂ).Countable) :
    Nonempty (Stage (Op K)ᵐᵒᵖ (Op K) τ (numbers C A) Q) := by
  have : Countable Q := q.to_subtype
  let Q' := Submodule.span ℚ (Set.range (Sum.elim (fun y : Q => y.1) fun p : Bool × _ => period (τ p.1) p.2))
  have le : Q ≤ Q' := fun y m => Submodule.subset_span ⟨.inl ⟨y, m⟩, rfl⟩
  have up {x : Bool → ι → ℂ} (o : Over Q x) : Over Q' x := fun f i => le (o f i)
  have : (typical V Q' A).NeBot := NeBot.comap_of_surj inferInstance fun b => by
    choose L m c using fun a => exists_bundle τ _ ((V a).comp ⟨fun _ => A, b⟩).c (((V a).comp ⟨fun _ => A, b⟩).isSymm ·)
    exact ⟨⟨b, L, m, c, fun f p => Submodule.subset_span ⟨.inr (f, p), rfl⟩⟩, rfl⟩
  have nz (s : {s : ι → ℤ // s ≠ 0}) : A *ᵥ s.1 ≠ 0 := fun e => s.2 (inj (by simpa))
  refine (eventually_const (f := typical V Q' A)).1 ?_
  filter_upwards [eventually_all.2 fun i => periodic (C.algebraic i), Slice.eventually (Sheaf.at_bot (K := K) (ι := α)),
    Slice.eventually (Sheaf.at_top (K := K) (ι := α)), Slice.eventually (eventually_all.2 fun i => Sheaf.rk_at (C.U i)),
    Slice.eventually (eventually_all.2 fun p : {p : _ × _ // p.1 ≤ p.2} => Sheaf.le_iff_at.1 (C.mono p.2)),
    eventually_countable_forall.2 fun p : Fin C.n × Bool × _ => bound (C.algebraic _) (C.algebraic _) (bot_le_top C p.1) p.2.1 (nz p.2.2),
    eventually_countable_forall.2 fun p : _ × Bool × _ => riemann (C.algebraic p.1) p.2.1 (nz p.2.2)] with X per bot top r m b rr
  have mono (x) : Monotone fun i => X.fibre (C.U i) x := fun i j l => iInf_mono fun o => Submodule.comap_mono (columnsOf_mono (m o ⟨(i, j), l⟩))
  have more (f x s d c) : Monotone fun i => X.secs (C.U i) f x s d c := fun i j l => inf_le_inf_left _ (Submodule.pi_mono fun _ _ => mono _ l)
  refine ⟨dim_op, X.L, X.M_eq, fun i => subsheaf X.L _ (per i), fun _ => mono _, fun _ _ _ _ _ => more _ _ _ _ _, fun {x} i o => ?_, fun o => ?_,
    fun {x} f s d c o => ?_, fun f s d c _ => inf_eq_left.2 fun ψ _ y _ => X.mem_fibre.2 fun o => by simp [C.last, top o], fun i o => ?_,
    fun i f x s d c β _ y o n q p => ?_, fun i f x s ε o n p => ?_⟩
  · obtain ⟨Y, h⟩ := exists_isCompl ((C.U i).at (X.pt x))
    have : IsCompl (columnsOf Y) (columnsOf ((C.U i).at (X.pt x))) :=
      .of_eq (by rw [← columnsOf_inf, h.symm.inf_eq_bot, columnsOf_bot]) (by rw [← columnsOf_sup, h.symm.sup_eq_top, columnsOf_top])
    exact ⟨Submodule.projection _ _ this ∘ₗ X.basis x, by simp [LinearMap.ker_comp, subsheaf, fibre, up o]⟩
  · exact eq_bot_iff.2 fun v m => (Submodule.mem_bot _).2 <| by
      ext a w; exact (smul_eq_zero_iff_right ((X.L a).ne_zero _)).1 <|
        congrFun (Lin.Sub.mem_bot.1 (bot (up o) ▸ C.zero ▸ X.mem_fibre.1 m (up o) w)) a
  · refine (X.sections_eq_cols_inf_pi ..).trans <| eq_bot_iff.2 fun ψ m => (Submodule.mem_bot _).2 ?_
    obtain ⟨n, l⟩ := Finite.exists_le fun a => (deg (X.L a) f s + d).toNat
    obtain ⟨y, p, q⟩ := X.exists_points f (n + 1)
    ext z a w
    have := Sheaf.allSections.eq_zero (m.1 w) p (fun a => by have := l a; simp only [Fintype.card_fin]; omega) fun j =>
      Lin.Sub.mem_bot.1 (bot (over_along (f := f) (s := s) (up o) (q j)) ▸ C.zero ▸ X.mem_fibre.1 (m.2 (y j) trivial) (over_along (up o) (q j)) w)
    simpa [θ_ne] using congr($this z a)
  · simp [subsheaf, X.realDim_fibre_eq_rk (up o), r (up o), Sheaf.Chain.size, Sheaf.Chain.top, Sheaf.Chain.bot]
  · refine le_trans ?_ (gain_le_numbers C A i f s d _)
    simp only [subsheaf_Γ, subsheaf_fibre]
    rw [excess_of_ge, sub_le_iff_le_add']
    exacts [b (i, f, ⟨s, n⟩) d c (up o) (fun j => le (q j)) p, le_inf (more _ _ _ _ _ i.castSucc_le_succ) (le_iInf fun j _ m => m.2 (y j) trivial)]
  · filter_upwards [rr (i.succ, f, ⟨s, n⟩) (up o) p, rr (i.castSucc, f, ⟨s, n⟩) (up o) p] with d u v c
    simp only [subsheaf_Γ, excess_of_ge (more f x s d c i.castSucc_le_succ)]
    have := size_mul_entry C A i f s
    simp only [Sheaf.Chain.size, Sheaf.Chain.top, Sheaf.Chain.bot] at this u v ⊢
    linarith [(u c).1, (v c).2]
