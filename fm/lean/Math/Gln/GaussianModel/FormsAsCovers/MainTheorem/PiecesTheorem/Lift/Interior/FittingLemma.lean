import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.SectionJets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.SectionAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open FormsAsCovers.Summit.Prime.Yoneda (Second sec_step)
open GaussianFoundations Grand Grand.Variety
open Split (row bar whole IsFlat)

variable (Y H) in
@[ext] structure Sect where
  e : Deg H
  s : Y.Ring
  mem : s ∈ Y.all.sec e

instance : Monoid (Sect Y H) where
  mul x y := ⟨x.e + y.e, x.s * y.s, Y.all.mul x.mem y.mem⟩
  one := ⟨0, 1, Y.all.one le_rfl⟩
  mul_assoc _ _ _ := Sect.ext (add_assoc ..) (mul_assoc ..)
  one_mul _ := Sect.ext (zero_add _) (one_mul _)
  mul_one _ := Sect.ext (add_zero _) (_root_.mul_one _)

variable {ρ σ τ : Sect Y H} {δ : ℝ}

@[simp] theorem Sect.e_mul : (ρ * σ).e = ρ.e + σ.e := rfl
@[simp] theorem Sect.e_pow : ∀ n : ℕ, (σ ^ n).e = n • σ.e | 0 => (zero_nsmul _).symm | n + 1 => by rw [pow_succ, e_mul, e_pow n, succ_nsmul]

theorem Sect.mem_of (σ : Sect Y H) (l : a + σ.e ≤ b) : σ.s ∈ Y.all.sec ↑(b - a) := Y.sec_le (le_sub_iff_add_le'.2 l : σ.e ≤ b - a) σ.mem

variable (M) in
structure Odd extends Second M where
  rank {a b : Deg H} {s} : s ∈ Y.all.sec ↑(b - a) → dm (app s a b).range = reach M a b s
  cross {a b c e : Deg H} {s t : Y.Ring} (y : Subring.center Y.Ring) : y * s ∈ Y.all.sec ↑(b - a) → t ∈ Y.all.sec ↑(e - b) → y * t ∈ Y.all.sec ↑(c - a) → s ∈ Y.all.sec ↑(e - c) →
    ∀ v, mul M b e t (app (y * s) a b v) = app s c e (mul M a c (y * t) v)
  source : ∃ N : Y.Mod H, IsPlain N ∧ M = spread N ∧ toSecond ≍ Second.odd N

theorem reach_move (fin : RamanujanBound.elen (M.obj a) ≠ ⊤) (J) (m : s ∈ Y.all.sec ↑(b - a)) : reach M a b (QuaternionForms.move J <| s ·) = reach M a b s :=
  let ⟨g, e⟩ := exists_move_on J (Set.countable_range s); (congrArg _ (funext fun n => e _ ⟨n, rfl⟩)).trans (reach_copy fin m g)

def odd (h : IsPlain M) : Odd (spread M) := ⟨.odd M, fun {a b s} m => have f := (h.isOver a).finite
  .trans (congrArg ENNReal.toReal (Rk_spread (U' := (mul M a b (od <| s ·)).hom.range) (V' := ⊥) (fun _ => .rfl) fun _ => .rfl).symm) <|
    (reach_move f TestsBoundedBy.odd m).trans ((reach_spread m).trans (reach_move f TestsBoundedBy.even m)).symm, fun {a b c e s t} y i j k l v => by
  let o : Y.Ring →+* Y.Ring := od.compLeft ℕ
  have copy s : ∃ g : Laurent.Sym, o s = g • s := (exists_move_on TestsBoundedBy.odd (Set.countable_range s)).imp fun _ e => funext fun n => e _ ⟨n, rfl⟩
  have mem {s D} (m : s ∈ Y.all.sec D) : o s ∈ Y.all.sec D := let ⟨g, e⟩ := copy s; e ▸ Y.hasSwaps.copy g m
  have fix : o y = y := by
    obtain ⟨g, e⟩ := copy y; obtain ⟨θ, -, _, -, inv, q⟩ := Y.hasSwaps g y.1
    rw [e, ← q, Subring.mem_center_iff.1 y.2 θ, mul_assoc, inv, _root_.mul_one]
  refine (unspread_mul M j _).trans <| (mul_mul (M := M) (mem i) (toEven_mem j) v).trans <| .trans (congrArg (mul M a e · v) ?_) <|
    (mul_mul (M := M) (toEven_mem k) (mem l) v).symm.trans (congrArg (mul M c e (o s)) (unspread_mul M k v)).symm
  rw [map_mul, map_mul, fix, toEven_central, Commute.left_comm (Subring.mem_center_iff.1 y.2 _), Commute.left_comm (Subring.mem_center_iff.1 y.2 (o s))]
  exact congrArg _ (funext fun n => commute_evenEmbedding_oddEmbedding (t n) (s n)), M, h, rfl, .rfl⟩

def Parted (U J N : GradedSubmodules M) (a : Deg H) (δ : ℝ) : Prop := row (J ⊔ N) a ≤ δ ∧ ex ((J ⊓ N).1 a) (U.1 a) ≤ δ

namespace Odd
variable (S : Odd M)

def shift (σ : Sect Y H) : Shifted M σ.e := ⟨S.app σ.s, by
  rintro a b _ _ rfl rfl x v
  induction x using DirectSum.Decomposition.inductionOn (Y.all.deg H) with
  | zero => simp
  | add _ _ p q => simp [p, q]
  | @homogeneous e y =>
    by_cases eq : e + a = b; swap
    · simp [M.act_of_ne y.2 eq, M.act_of_ne (a := a + σ.e) (b := b + σ.e) y.2 (by simpa [← add_assoc])]
    obtain rfl := eq_sub_of_add_eq eq
    simpa only [mul, add_sub_add_right_eq_sub, Y.all.of_value y.2] using S.comm σ.mem (Y.all.value_mem y.2) v⟩

def ker (σ : Sect Y H) : GradedSubmodules M := (S.shift σ).comap ⊥

def rest (ρ σ : Sect Y H) : GradedSubmodules M := (S.shift σ).map ⊤ ⊔ S.ker ρ

theorem ker_apply (h : a + σ.e = b) : (S.ker σ).1 a = (S.app σ.s a b).ker := h ▸ rfl

theorem ker_mul (h : a + σ.e = b) : (S.ker (ρ * σ)).1 a = ((S.ker ρ).1 b).comap (S.app σ.s a b) := by
  rw [S.ker_apply (b := b + ρ.e) (by rw [← h, Sect.e_mul]; abel)]
  exact Submodule.ext fun v => (S.comp (σ.mem_of h.le) (ρ.mem_of le_rfl) v).symm.congr_left

theorem ker_le : S.ker σ ≤ S.ker (ρ * σ) := GradedSubmodules.le_iff.2 fun _ => (LinearMap.ker_le_comap _).trans (S.ker_mul rfl).ge

theorem ker_one : S.ker 1 = ⊥ := bot_unique <| GradedSubmodules.le_iff.2 fun a v m => by
  rw [S.ker_apply (σ := 1) (add_zero a)] at m; exact ((S.central 1 (Y.all.one (by simp)) v).trans (mul_self v)).symm.trans m

variable [HasLengths M]

theorem ex_range {V W : Type} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] [AddCommGroup W] [Module Y.Cᵐᵒᵖ W] (f : V →ₗ[Y.Cᵐᵒᵖ] W) (U) : ex ⊤ (.comap f U) = ex f.range U :=
  congrArg ENNReal.toReal <| le_antisymm (LinearMap.range_le_iff_comap.1 (le_refl f.range) ▸ Rk.comap_le f f.range U)
    ((Rk.mono (Submodule.map_top f).ge (Submodule.map_comap_le f U)).trans (Rk.map_le ..))

theorem row_ker (h : a + σ.e = b) : row (S.ker σ) a = reach M a b σ.s := by rw [row, S.ker_apply h, ← S.rank (σ.mem_of h.le)]; exact ex_range ..

theorem bar_ker (l : a ≤ b) : bar (S.ker σ) a b = reach M a (b + σ.e) σ.s := by
  let one : Sect Y H := ⟨b - a, 1, Y.all.one (sub_nonneg.2 l)⟩
  rw [Split.bar_eq, ← _root_.mul_one σ.s, ← show S.app one.s a b = Split.equation M a b from LinearMap.ext (S.central 1 one.mem), ← S.ker_mul (σ := one) (add_sub_cancel ..)]
  exact S.row_ker (σ := σ * one) (by simp only [Sect.e_mul, one]; abel)

theorem row_mul_le (h : a + σ.e = b) : row (S.ker (τ * ρ * σ)) a ≤ row (S.ker ρ) b := by
  rw [row, S.ker_mul h, ex_range]; exact ENNReal.toReal_mono (Rk_row_ne_top (‹HasLengths M› b).1 _ _) (Rk.mono le_top (GradedSubmodules.le_iff.1 S.ker_le b))

theorem parted (comm : Commute ρ σ) (h : a + σ.e = b) (p : row (S.ker (ρ * σ)) a ≤ row (S.ker (ρ * σ * σ)) a + δ) (q : row (S.ker (ρ * σ)) b ≤ row (S.ker (ρ * σ * σ)) a + δ) :
    Parted (S.ker ρ) (S.ker (ρ * σ)) (S.rest ρ σ) b δ := by
  have le := GradedSubmodules.le_iff.1 (comm.eq ▸ S.ker_le : S.ker ρ ≤ S.ker (ρ * σ)) b
  have eq : (S.rest ρ σ).1 b = (S.app σ.s a b).range ⊔ (S.ker ρ).1 b := congrArg (· ⊔ _) (((S.shift σ).map_apply h ⊤).trans (Submodule.map_top _))
  change ex ⊤ ((S.ker _).1 b ⊔ (S.rest ρ σ).1 b) ≤ δ ∧ ex ((S.ker _).1 b ⊓ (S.rest ρ σ).1 b) _ ≤ δ
  simp only [row, S.ker_mul h, ex_range] at p q; rw [eq]
  generalize (S.app σ.s a b).range = I, (S.ker ρ).1 b = U, (S.ker (ρ * σ)).1 b = J at *
  have m := ex_eq J (I ⊔ U); have e : J ⊔ (I ⊔ U) = I ⊔ J := by rw [sup_left_comm, sup_of_le_left le]
  rw [Products.Rough.ex_eq' J, e] at m; rw [Products.Rough.ex_eq' I J, Products.Rough.ex_eq'] at p q
  rw [Products.Rough.ex_eq' ⊤, Products.Rough.ex_eq' (J ⊓ _), e, sup_of_le_left (le_inf le le_sup_right)]; rw [top_sup_eq] at q ⊢
  constructor <;> linarith

end Odd

variable (M) in
def Sect.rank (σ : Sect Y H) (a : Deg H) : ℝ := reach M a (a + σ.e) σ.s

section
variable [HasLengths M]

theorem Sect.rank_le (x y z : Sect Y H) (a) : (x * y * z).rank M a ≤ y.rank M (a + z.e) :=
  (reach_mul_le' (b := a + z.e) (c := a + (x.e + y.e + z.e)) (‹HasLengths M› _).1 (z.mem_of le_rfl) ((x * y).mem_of (le_of_eq (by rw [e_mul]; abel)))).trans
    (reach_mul_le (‹HasLengths M› _).1 (y.mem_of le_rfl) (x.mem_of (le_of_eq (by abel))))

theorem Sect.frobenius (x y z : Sect Y H) (a) : (x * y).rank M (a + z.e) + (y * z).rank M a ≤ y.rank M (a + z.e) + (x * y * z).rank M a := by
  have eq (σ : Sect Y H) {a} b (h : a + σ.e = b) : σ.rank M a = dm (mul M a b σ.s).hom.range := h ▸ rfl
  have comp (σ τ : Sect Y H) {a} b {c} (h : a + τ.e = b) (k : b + σ.e = c) : (mul M a c (σ * τ).s).hom.range = .map (mul M b c σ.s).hom (mul M a b τ.s).hom.range :=
    (congrArg _ (LinearMap.ext fun v => (mul_mul (τ.mem_of h.le) (σ.mem_of k.le) v).symm)).trans (LinearMap.range_comp ..)
  have p : a + (y * z).e = a + z.e + y.e := by rw [e_mul]; abel
  rw [mul_assoc, eq (x * y) (a + z.e + y.e + x.e) (by rw [e_mul]; abel), eq (x * (y * z)) (a + z.e + y.e + x.e) (by rw [e_mul, e_mul]; abel), eq _ _ p, eq y _ rfl,
    comp x y _ rfl rfl, comp x _ _ p rfl, dim_map_eq_sub_dim_inf_ker, dim_map_eq_sub_dim_inf_ker]
  linarith [dim_submodule_mono (inf_le_inf_right (mul M _ (a + z.e + y.e + x.e) x.s).hom.ker ((comp y z (a := a) _ rfl rfl).trans_le LinearMap.map_le_range))]

theorem Odd.loss_le (S : Odd M) {x v E : Deg H} (h : σ.rank M (x + τ.e) ≤ (τ * (σ * τ)).rank M x + δ) (cσ : Cvx σ.e.1) (cτ : Cvx τ.e.1) (cx : Cvx (x - o).1) (cv : Cvx (x + v - o).1)
    (lo : 0 ≤ v) (hi : v ≤ E) (passes : ∀ b c, Cvx (b - o).1 → Cvx (c - o).1 → τ.e - E ≤ c - b → Passes M τ.s b c) : Split.loss (S.ker (σ * τ)) x (x + v) ≤ 2 * δ := by
  have left (σ : Sect Y H) (c : Cvx σ.e.1) : (τ * σ).rank M x ≤ bar (S.ker σ) x (x + v) := by
    rw [S.bar_ker (le_add_of_nonneg_right lo)]
    exact (passes (x + v + σ.e) (x + (τ.e + σ.e)) (convex_add cv c) (convex_add (c := τ.e + σ.e) cx (cτ.add c)) ((sub_le_sub_left hi _).trans_eq (by abel))).left
      (σ.mem_of (by simpa)) ((τ * σ).mem_of le_rfl)
  have right : row (S.ker (σ * τ)) (x + v) ≤ σ.rank M (x + τ.e) := by
    rw [S.row_ker (b := x + τ.e + v + σ.e) (by rw [Sect.e_mul]; abel)]
    exact ((passes _ (x + τ.e) cv (convex_add cx cτ) ((sub_le_sub_left hi _).trans_eq (by abel))).right (σ.mem_of (by simpa))
      ((σ * τ).mem_of (le_of_eq (by rw [Sect.e_mul]; abel)))).trans ((S.bar_ker (le_add_of_nonneg_right lo)).ge.trans ((Split.bar_le_left ..).trans (S.row_ker rfl).le))
  have same : row (S.ker (σ * τ)) x ≤ _ := (S.row_ker rfl).trans_le (one_mul σ ▸ Sect.rank_le (M := M) 1 σ τ x)
  rw [Split.loss]; linarith [left (σ * τ) (cσ.add cτ)]

end

variable [HasLengths M] {U J N : GradedSubmodules M} in
theorem flat_parts {p} (f : IsFlat (whole U) p a δ) (x : U ≤ J) (y : U ≤ N) (h : ∀ n ≤ d + 1, Parted U J N (a + n • p) δ) : IsFlat (whole J) p a ((1 + 2 ^ (d + 2)) * δ) := by
  rintro 𝔸 _ rfl; linarith [Split.koszulLength_add_le_of_compl (s := 𝔸.cen) x y h, f 𝔸 rfl, Products.Rough.submoduleKoszulLength_nonneg (z := 𝔸.cen) 𝔸.mem (whole N) a]

theorem Parted.symm {U J N : GradedSubmodules M} (h : Parted U J N a δ) : Parted U N J a δ := by rwa [Parted, sup_comm, inf_comm]

theorem eventually_round (d : ℕ) : ∀ᶠ C : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} [HasLengths M] {U J N : GradedSubmodules M} {p h a b : Deg H} {δ},
    U ≤ J → U ≤ N → IsAmple (Y.all.rich H) p → p ≤ h → Cvx h.1 → (∀ n : ℤ, |n| ≤ C → a + n • p ≤ b + n • h ∧ IsFlat (whole U) p (a + n • p) δ ∧ Parted U J N (a + n • p) δ ∧
      Split.loss J (a + n • p) (b + n • h) ≤ δ) → IsFlat (whole J) h b (C * δ) := by
  obtain ⟨K, key⟩ := (Split.eventually_raise d 1).exists
  filter_upwards [eventually_ge_atTop (2 * K + d + 1), eventually_ge_atTop (K * (1 + 2 ^ (d + 2)))] with C long big P _ X Y H M _ U J N p h a b δ x y am le ch near
  have pos := (near 0 (by simp)).2.1.nonneg am
  have two : 0 ≤ 2 ^ (d + 2) * δ := by positivity
  refine (key (δ := (1 + 2 ^ (d + 2)) * δ) am le ch ch (convex_of (convex_nsmul ch 0)) (by positivity) fun i j _ _ => ?_).mono ?_
  · have l (n) (k : n ≤ d + 1) := near (i + j + n) (by rw [abs_le] at *; omega)
    obtain ⟨u, f, -⟩ := near (i + j) (by rw [abs_le] at *; omega)
    simp only [add_smul, ← add_assoc, natCast_zsmul] at l u f
    exact ⟨_, u, flat_parts f x y fun n k => (l n k).2.2.1, fun n k => by rw [Split.miss_whole]; linarith [(l n k).2.2.2]⟩
  grw [← show ((K * (1 + 2 ^ (d + 2)) : ℕ) : ℝ) ≤ C from mod_cast big]; push_cast; linarith

end FormsAsCovers.Summit.Prime.Interior
