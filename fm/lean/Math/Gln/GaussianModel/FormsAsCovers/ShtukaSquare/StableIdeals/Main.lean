import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.StableIdeals.SubsequenceDiagonals
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Cokernel
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.MatrixUpperBound

noncomputable section
namespace FormsAsCovers.Blur.Steady
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Image
open Grand.Variety (late ev od commute_evenEmbedding_oddEmbedding)
open FormsAsCovers.Blur.True (termwise)
open scoped ENNReal

variable {F ι κ : Type} [OpField F]

local notation "R" => UltraPower F late

def rationalBidegrees : AddSubgroup (ℝ × ℝ) := ((Rat.castHom ℝ).prodMap (Rat.castHom ℝ)).toAddMonoidHom.range

variable {𝒮 : ℝ × ℝ → AddSubgroup (UltraPower F late)} (B : Space₂ 𝒮) {D : ℝ × ℝ} {𝔞 𝔟 𝔠 : Gens (UltraPower F late)}

def row (p : κ → (ℝ × ℝ) × R) (D : ℝ × ℝ) : Submodule B.Λ B.Amb := ⨆ k, (B.Γ (D - (p k).1)).map (DistribSMul.toLinearMap B.Λ B.Amb (p k).2)

def len (p : κ → (ℝ × ℝ) × R) (D : ℝ × ℝ) : ℝ := (B.G (row B p D) ⊥).toReal

structure HasJumps : Prop where
  mem {D : ℝ × ℝ} {x : ℕ → R} : D ∈ rationalBidegrees → (∀ m, x m ∈ 𝒮 D) → ∀ᶠ j in fast, jump j x ∈ 𝒮 D
  tendsto {κ : Type} [Fintype κ] {a : κ → ℝ × ℝ} {x : κ → ℕ → R} {D : ℝ × ℝ} : D ∈ rationalBidegrees → (∀ k, a k ∈ rationalBidegrees) → (∀ k m, x k m ∈ 𝒮 (a k)) →
    ∀ᶠ j in fast, Tendsto (fun m => len B (fun k => (a k, x k m)) D) late (𝓝 (len B (fun k => (a k, jump j (x k))) D))

theorem hasJumps {K : Type} [OpField K] [Grand.Variety.Consts K F] {d : ℕ} [NeZero d] (X : True.Tower K F late (Fin 2) d) : HasJumps X.space₂ := by
  have eq (q : ℚ × ℚ) : True.real ![q.1, q.2] = ![(q.1 : ℝ), q.2] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  refine ⟨?_, ?_⟩
  · rintro _ x ⟨q, rfl⟩ h
    have := @jump_mem _ _ _ _ _ _ _ _ _ X ![q.1, q.2] _ x
    rw [eq] at this; exact this h
  · rintro κ _ a x _ ⟨q, rfl⟩ r h
    choose b e using r
    obtain rfl : (fun k => (((b k).1 : ℝ), ((b k).2 : ℝ))) = a := funext e
    have := tendsto_jump X (a := ![q.1, q.2]) (x := x) (t := fun k => ![(q - b k).1, (q - b k).2]) fun k m => by
      rw [show ![q.1, q.2] - ![(q - b k).1, (q - b k).2] = ![(b k).1, (b k).2] by simp, eq]; exact h k m
    simp only [eq] at this
    simp only [Prod.fst_sub, Prod.snd_sub, Rat.cast_sub] at this
    exact this

variable (𝒮) in
def IsSteady (𝔞 : Gens R) : Prop := ∀ p ∈ 𝔞, p.1 ∈ rationalBidegrees ∧ p.2 ∈ 𝒮 p.1 ∧ ∀ᶠ j in fast, (p.1, fastSubsequence j p.2) ∈ 𝔞

namespace IsSteady

theorem empty : IsSteady 𝒮 ∅ := fun _ => False.elim

theorem union (a : IsSteady 𝒮 𝔞) (b : IsSteady 𝒮 𝔟) : IsSteady 𝒮 (𝔞 ∪ 𝔟) := fun p =>
  Or.rec (fun m => (a p m).imp_right (.imp_right (·.mono fun _ => .inl))) fun m => (b p m).imp_right (.imp_right (·.mono fun _ => .inr))

theorem mul (h : IsAlgebra 𝒮) (a : IsSteady 𝒮 𝔞) (b : IsSteady 𝒮 𝔟) : IsSteady 𝒮 (𝔞.mul 𝔟) := Set.forall_mem_image2.2 fun p m q n =>
  ⟨add_mem (a p m).1 (b q n).1, h.mul_mem (a p m).2.1 (b q n).2.1, by
    filter_upwards [(a p m).2.2, (b q n).2.2, jump_mul (fun _ => p.2) fun _ => q.2] with j x y e
    exact ⟨_, x, _, y, congrArg _ e.symm⟩⟩

theorem map (a : IsSteady 𝒮 𝔞) {φ : R ≃+* R} {γ : F →ₒ F} (e : ∀ s, φ s = UltraPower.map late γ s) (k : ∀ {D s}, s ∈ 𝒮 D → φ s ∈ 𝒮 D) : IsSteady 𝒮 (𝔞.map φ) :=
  Set.forall_mem_image.2 fun ⟨D, s⟩ m => ⟨(a _ m).1, k (a _ m).2.1, by
    obtain ⟨z, rfl⟩ := UltraPower.mk_surjective late s
    filter_upwards [(a _ m).2.2, jump_mk fun _ => z, jump_mk fun _ n => γ (z n)] with j x y w
    exact ⟨_, x, by simp only [Prod.map, e, fastSubsequence, y, UltraPower.map_mk, w]⟩⟩

end IsSteady

variable {B} {p : κ → (ℝ × ℝ) × UltraPower F late} {γ : UltraPower F late →+* UltraPower F late}

theorem row_ne_top (m : ∀ k, (p k).2 ∈ 𝒮 (p k).1) (D Z) : B.G (row B p D) Z ≠ ∞ :=
  B.len_ne_top (D := D) (iSup_le fun k => Submodule.map_le_iff_le_comap.2 fun _ n => by simpa using B.smul_mem (m k) n)

theorem len_map (h : B.Keeps γ) (m : ∀ k, (p k).2 ∈ 𝒮 (p k).1) (D) : len B (fun k => ((p k).1, γ (p k).2)) D = len B p D := by
  rw [len, len, row, row, len_iSup, len_iSup (ι := κ)]
  exact congrArg _ (iSup_congr fun S => h.len D fun k : S => m k)

theorem len_sub (m : ∀ k, (p k).2 ∈ 𝒮 (p k).1) (f : ι → κ) (D) : len B p D - len B (p <| f ·) D = (B.G (row B p D) (row B (p <| f ·) D)).toReal := by
  rw [len, ← B.G.add_of_le (show row B (p <| f ·) D ≤ row B p D from iSup_le fun i => le_iSup_of_le (f i) le_rfl) bot_le, ENNReal.toReal_add (row_ne_top m _ _) (row_ne_top (m <| f ·) _ _)]
  exact add_sub_cancel_right ..

variable [Fintype ι] {b : ι → ℝ × ℝ} {P : ι → UltraPower F late}

def products {κ : ι → Type} (b : ι → ℝ × ℝ) (P : ι → R) (γ : R → R) (p : ∀ l, κ l → (ℝ × ℝ) × R) (k : Σ l, κ l) : (ℝ × ℝ) × R :=
  (b k.1 + (p k.1 k.2).1, od (P k.1) * ev (γ (p k.1 k.2).2))

variable (h : IsAlgebra 𝒮) (mem : ∀ l, P l ∈ 𝒮 (b l))
include h mem

theorem products_mem {κ : ι → Type} {p : ∀ l, κ l → (ℝ × ℝ) × R} (keeps : B.Keeps γ) (m : ∀ l k, (p l k).2 ∈ 𝒮 (p l k).1) (k) :
    (products b P γ p k).2 ∈ 𝒮 (products b P γ p k).1 := h.mul_mem (h.move_mem _ (mem _)) (h.move_mem _ (keeps.mem (m ..)))

theorem len_products {κ κ' : ι → Type} {p : ∀ l, κ l → (ℝ × ℝ) × R} (keeps : B.Keeps γ) (m : ∀ l k, (p l k).2 ∈ 𝒮 (p l k).1) (f : ∀ l, κ' l → κ l) (D) :
    len B (products b P γ p) D - len B (products b P γ fun l k => p l (f l k)) D ∈ Set.Icc 0 (∑ l, (len B (p l) (D - b l) - len B (p l <| f l ·) (D - b l))) := by
  have k := (B.keeps_move h TestsBoundedBy.even).comp keeps
  have e {κ : ι → Type} (p : ∀ l, κ l → (ℝ × ℝ) × R) : row B (products b P γ p) D =
      ⨆ l, (row B (fun k => ((p l k).1, ev (γ (p l k).2))) (D - b l)).map (DistribSMul.toLinearMap B.Λ B.Amb (od (P l))) := by
    simp only [row, iSup_sigma, Submodule.map_iSup, ← Submodule.map_comp, products, sub_sub]
    exact iSup_congr fun _ => iSup_congr fun _ => congrArg₂ _ (LinearMap.ext fun _ => mul_smul ..) rfl
  have x := len_sub (B := B) (products_mem h mem keeps m) (Sigma.map id f) D
  refine Set.mem_of_eq_of_mem x ⟨ENNReal.toReal_nonneg, ?_⟩
  have m' (l i) : ev (γ (p l i).2) ∈ 𝒮 (p l i).1 := k.mem (m l i)
  have y (l) := (congrArg₂ (· - ·) (len_map k (m l) (D - b l)) (len_map k (m l <| f l ·) (D - b l))).symm.trans
    (len_sub (B := B) (p := fun i => ((p l i).1, ev (γ (p l i).2))) (m' l) (f l) (D - b l))
  have fin (l Z) := row_ne_top (B := B) (p := fun i => ((p l i).1, ev (γ (p l i).2))) (m' l) (D - b l) Z
  rw [Finset.sum_congr rfl fun l _ => y l, ← ENNReal.toReal_sum fun l _ => fin l _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun l _ => fin l _) ?_
  change B.G _ (row B (products b P γ fun l k => p l (f l k)) D) ≤ _
  rw [e, e]
  exact (B.G.iSup_le_sum ..).trans (Finset.sum_le_sum fun l _ => (B.G.anti_right (le_iSup _ l)).trans (B.G.map_le ..))

variable (jumps : HasJumps B) {g : ℕ → F →ₒ F} (keeps : ∀ m, B.Keeps (UltraPower.map late (g m)).toRingHom) (keeps' : B.Keeps (termwise g).toRingHom)
  (rat : D ∈ rationalBidegrees) (rat' : ∀ l, b l ∈ rationalBidegrees)
include jumps keeps keeps' rat rat'

theorem tendsto_products {𝔞 : ι → Gens R} (steady : ∀ l, IsSteady 𝒮 (𝔞 l)) : ∀ᶠ j in fast,
    Tendsto (fun m => len B (products b P (UltraPower.map late (g m)) fun l (p : 𝔞 l) => p) D) late
      (𝓝 (len B (products b (fastSubsequence j <| P ·) (termwise g) fun l (p : 𝔞 l) => p) D)) := by
  simp only [Metric.tendsto_nhds]
  refine Model.eventually_pos (fun ε pos => ?_) fun _ _ _ l h => h.mono fun _ k => k.trans_le l
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (half_pos pos) (Fintype.card ι)
  have m (l) (p : 𝔞 l) := (steady l p p.2).2.1
  choose S near using fun l => exists_finset_near B.G (row_ne_top (m l) (D - b l) ⊥) ((B.G.self _).trans_lt (ENNReal.ofReal_pos.2 pη))
  replace near (l) := (len_sub (m l) (fun p : S l => p.1) (D - b l)).trans_le (ENNReal.toReal_lt_of_lt_ofReal (near l)).le
  filter_upwards [eventually_all.2 fun l => jumps.mem (rat' l) fun _ => mem l, eventually_all.2 fun l => eventually_all.2 fun p : S l => (steady l _ p.1.2).2.2,
    eventually_all.2 fun l => jumps.tendsto (sub_mem rat (rat' l)) (fun p : S l => (steady l _ p.1.2).1) fun p _ => m l p,
    jumps.tendsto rat (fun k : Σ l, S l => add_mem (rat' k.1) (steady _ _ k.2.1.2).1) fun k n => products_mem h mem (keeps n) (fun l (p : S l) => m l p) k,
    eventually_all.2 fun k : Σ l, S l => (jump_mul (fun _ => od (P k.1)) fun n => ev (UltraPower.map late (g n) k.2.1.1.2)).and <|
      (jump_move TestsBoundedBy.odd fun _ => P k.1).and <| (jump_move TestsBoundedBy.even fun n => UltraPower.map late (g n) k.2.1.1.2).and (jump_map g fun _ => k.2.1.1.2)]
    with j mem' stay same lim eq
  replace same (l) := tendsto_nhds_unique tendsto_const_nhds (same l)
  replace lim : Tendsto (fun n => len B (products b P (UltraPower.map late (g n)) fun l (p : S l) => p) D) late
      (𝓝 (len B (products b (fastSubsequence j <| P ·) (termwise g) fun l (p : S l) => (p.1.1.1, fastSubsequence j p.1.1.2)) D)) :=
    (congrArg (len B · D) (funext fun k => congrArg _ ((eq k).1.trans (congrArg₂ _ (eq k).2.1 ((eq k).2.2.1.trans (congrArg _ (eq k).2.2.2)))))).subst
      (motive := fun x => Tendsto _ _ (𝓝 x)) lim
  refine (Metric.tendsto_nhds.1 lim _ (half_pos pos)).mono fun n l => ?_
  obtain ⟨x, x'⟩ := len_products h mem (keeps n) m (fun l (p : S l) => p.1) D
  obtain ⟨y, y'⟩ := len_products h mem' keeps' m (fun l (p : S l) => ⟨_, stay l p⟩) D
  simp only [← same] at y'
  have z := Finset.sum_le_card_nsmul .univ _ _ fun l _ => near l
  rw [Finset.card_univ, nsmul_eq_mul] at z
  rw [Real.dist_eq, abs_lt] at l ⊢
  simp only [show ∀ φ : R →ₒ R, ⇑φ.toRingHom = φ from fun _ => rfl] at x x' y y'
  constructor <;> linarith [l.1, l.2]

end FormsAsCovers.Blur.Steady
