import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts
import Gln.Reciprocity.FontaineMazur.Ground.Defs

noncomputable section

open Set MetricLattice

namespace FontaineMazurTheory.Local.Kernel

open Bundle

variable {Λ : DepthSpace} {δ η Δ q : Λ}

section

variable {E : Bundle Λ} {A A' B : E.Sub}

def gap (A B : E.Sub) : ℝ := (A ⊔ B).deg + (A ⊓ B).deg - A.deg - B.deg

theorem contact_le_gap (hA : A.FinDeg) (hB : B.FinDeg) (h : 0 ≤ δ) : contact δ A B ≤ gap A B := by
  have := liouville hA hB h
  unfold gap; linarith

theorem gap_nonneg (hA : A.FinDeg) (hB : B.FinDeg) : 0 ≤ gap A B := by
  simpa using contact_le_gap hA hB le_rfl

theorem relVal_join_le {L : Type*} [Lattice L] [ValuedLattice L] (a b c : L) :
    relVal (a ⊔ b) c ≤ relVal a c + relVal b c := by
  have := relVal_inf_add_relVal_sup_le a c b c
  rw [sup_idem] at this
  linarith [relVal_nonneg (a ⊓ b) (c ⊓ c)]

theorem relVal_le_add_inf {L : Type*} [Lattice L] [ValuedLattice L] (a b c : L) :
    relVal a c ≤ relVal a b + relVal (a ⊓ b) c := by
  simpa [relVal] using relVal_triangle a (a ⊓ b) c

theorem relVal_red_inf_vadd_le (hδ : 0 ≤ δ) (hη : 0 ≤ η) (deep : δ + η ≤ Δ) (le : q ≤ δ + η) (A B : E.Sub) :
    relVal (A.red Δ ⊓ (-δ +ᵥ E.o)) (B.red q) ≤ lengthMod η A B := by
  rw [lengthMod, ← Lat.relVal_vadd (-δ) (A.red η), ← Sub.red_add_inf_vadd hδ hη, ← Sub.red_add_inf_vadd hδ hη]
  exact relVal_mono (inf_le_inf_right _ (Sub.red_anti deep _)) (inf_le_left.trans (Sub.red_anti le _))

theorem lengthMod_add_le (hδ : 0 ≤ δ) (hη : 0 ≤ η) (le : A' ≤ A) (B : E.Sub) :
    lengthMod (δ + η) A' B ≤ lengthMod δ A' (A ⊓ B) + lengthMod η A B := by
  have deep : δ ≤ δ + η := le_add_of_nonneg_right hη
  refine (relVal_le_add_inf _ ((A ⊓ B).red δ) _).trans (add_le_add (relVal_mono (Sub.red_anti deep _) le_rfl) ?_)
  refine le_trans ?_ (relVal_red_inf_vadd_le hδ hη le_rfl le_rfl A B)
  rw [← relVal_sup_eq_of_le (Sub.red_mono (inf_le_right : A ⊓ B ≤ B) (δ + η)) (A.red _ ⊓ _),
    inf_sup_assoc_of_le _ (Sub.red_mono inf_le_left _), sup_comm, Sub.red_sup_vadd deep]
  exact relVal_mono (inf_le_inf_right _ (Sub.red_mono le _)) le_rfl

theorem lengthMod_le_sum {T : ℕ → E.Sub} {f g : ℕ → Λ} (n : ℕ) (hT : Antitone T) (first : T 0 = ⊤)
    (hf : Antitone f) (f0 : ∀ i, 0 ≤ f i) (g0 : ∀ i, 0 ≤ g i) (last : f (n + 1) = 0)
    (h : ∀ i ≤ n, A.red (f i) ≤ (T i).red (f i)) (le : ∀ i ≤ n, q ≤ f (i + 1) + g i) :
    lengthMod q A B ≤ ∑ i ∈ .range (n + 1), lengthMod (g i) (T i) B := by
  obtain ⟨Δ, deep⟩ : ∃ Δ, ∀ i ≤ n, f (i + 1) + g i ≤ Δ := ⟨∑ i ∈ .range (n + 1), (f (i + 1) + g i), fun i hi =>
    Finset.single_le_sum (f := fun i => f (i + 1) + g i) (fun i _ => add_nonneg (f0 _) (g0 _)) (by simp; omega)⟩
  have fΔ i (hi : i ≤ n) : f (i + 1) ≤ Δ := (le_add_of_nonneg_right (g0 i)).trans (deep i hi)
  have qΔ : q ≤ Δ := (le n le_rfl).trans (deep n le_rfl)
  have each i (hi : i ≤ n) := relVal_red_inf_vadd_le (f0 _) (g0 i) (deep i hi) (le i hi) (T i) B
  have key : ∀ i ≤ n, ∃ R, R ≤ -f (i + 1) +ᵥ E.o ∧ A.red Δ ≤ (T i).red Δ ⊔ R ∧
      relVal R (B.red q) ≤ ∑ k ∈ .range i, lengthMod (g k) (T k) B := by
    intro i hi
    induction i with
    | zero =>
      exact ⟨-Δ +ᵥ E.o, Lat.vadd_le_vadd (neg_le_neg (fΔ 0 hi)) le_rfl, le_sup_of_le_left (Sub.red_mono (by simp [first]) _),
        by simpa using relVal_nonpos_iff.2 ((Sub.le_red Δ B).trans (Sub.red_anti qΔ B))⟩
    | succ i ih =>
      obtain ⟨R, hR, hA, small⟩ := ih (by omega)
      refine ⟨R ⊔ (T i).red Δ ⊓ (-f (i + 1) +ᵥ E.o),
        (sup_le hR inf_le_right).trans (Lat.vadd_le_vadd (neg_le_neg (hf (by omega))) le_rfl), ?_, ?_⟩
      · rw [← sup_inf_assoc_of_le _ hR, inf_comm, ← sup_inf_assoc_of_le _ (le_sup_of_le_right (Sub.red_mono (hT i.le_succ) _)),
          Sub.red_sup_vadd (fΔ i (by omega)), sup_comm R]
        exact le_inf ((Sub.red_anti (fΔ i (by omega)) _).trans (h _ hi)) hA
      · rw [Finset.sum_range_succ]
        exact (relVal_join_le ..).trans (add_le_add small (each i (by omega)))
  obtain ⟨R, -, hA, small⟩ := key n le_rfl
  have top := each n le_rfl
  rw [last, neg_zero, zero_vadd, inf_of_le_left (Sub.red_le_o ((f0 _).trans (fΔ n le_rfl)) _)] at top
  rw [Finset.sum_range_succ, lengthMod, ← Sub.red_sup_vadd qΔ A, relVal_sup_eq_of_le (Sub.le_red ..)]
  linarith [relVal_mono hA (le_refl (B.red q)), relVal_join_le ((T n).red Δ) R (B.red q)]

end

variable {G : Ground Λ} {A B C A' B' M Y : G.Sub} {a a' b m s : ℝ}

local notation "𝐥" => Tensor.left (Ground.tensor G)
local notation "𝐫" => Tensor.right (Ground.tensor G)

def common (A B A' B' : G.Sub) : G.Sub := (𝐥 A ⊔ 𝐫 B') ⊓ (𝐥 B ⊔ 𝐫 A')

def excess (A B A' B' : G.Sub) : ℝ := gap (common A B A' B') (𝐥 B)

theorem common_inf (A B A' B' : G.Sub) : common A B A' B' ⊓ 𝐥 B = 𝐥 (A ⊓ B) ⊔ 𝐥 B ⊓ 𝐫 B' := by
  rw [common, inf_assoc, inf_of_le_right (le_sup_left : 𝐥 B ≤ _), inf_comm, G.tensor.left_inf_sup, inf_comm B]

theorem common_sup (A B A' B' : G.Sub) :
    common A B A' B' ⊔ 𝐥 B = 𝐥 B ⊔ 𝐥 (A ⊔ B) ⊓ 𝐫 A' ⊔ 𝐫 (A' ⊓ B') := by
  rw [common, inf_comm, inf_sup_assoc_of_le _ le_sup_left, sup_inf_assoc_of_le _ le_sup_right, sup_right_comm, ← map_sup,
    G.tensor.right_inf_sup, sup_assoc]

theorem deg_left_sup_left_inf_right (h : FinLE B C) (hY : Y.FinDeg) :
    (𝐥 B ⊔ 𝐥 C ⊓ 𝐫 Y).deg = B.deg + (val Y * (C.deg - B.deg) + (val C - val B) * Y.deg) := by
  rw [G.tensor.degree_sup_inf Sub.deg Sub.deg (by fin_deg) h hY inf_le_left le_rfl, G.tensor.deg_left h.finDeg_left]
  simp

theorem deg_leading_le (hM : M.FinDeg) (le : M ≤ 𝐥 C) (lo : SlopesGE Sub.deg B C a) (hi : SlopesLE Sub.deg B C a')
    (loY : SlopesGE Sub.deg ⊥ Y b) (hiY : SlopesLE Sub.deg Y ⊤ m) (pos : -s ≤ a + b) :
    M.deg - (M ⊓ 𝐥 B).deg + s * relVal M (𝐥 B) ≤
      val Y * (C.deg - B.deg) + (val C - val B) * (Y.deg + s * val Y) + (a' + m + s) * relVal M (𝐥 B ⊔ 𝐫 Y) := by
  have BC := G.tensor.left_mono lo.le
  have h₁ := ((G.tensor.slopesGE lo loY).sup_of_le (U := 𝐥 B) (by fin_deg) (by simp)).mono pos
  have h₂ := G.tensor.slopesLE hi hiY
  simp only [map_top, inf_top_eq] at h₂
  rw [sup_comm] at h₁
  have key := h₁.deg_le_add h₂ (X := M ⊔ 𝐥 B) (by fin_deg) le_sup_right (sup_le le BC)
  have e : relVal (M ⊔ 𝐥 B) (𝐥 B ⊔ 𝐥 C ⊓ 𝐫 Y) = relVal M (𝐥 B ⊔ 𝐫 Y) := by
    rw [relVal_sup_eq_of_le le_sup_left, inf_comm, ← sup_inf_assoc_of_le _ BC, relVal_inf_eq_of_le le]
  have v := val_sub_val (M ⊔ 𝐥 B) (𝐥 B ⊔ 𝐥 C ⊓ 𝐫 Y)
  rw [e, G.tensor.val_subquotientTensor, relVal_of_ge lo.le, G.dim_eq] at v
  rw [e, deg_left_sup_left_inf_right lo.finLE loY.finDeg_right] at key
  have sm := IsDegree.supermodular Sub.deg hM (G.tensor.finDeg_left lo.finDeg_left)
  rw [G.tensor.deg_left lo.finDeg_left, G.dim_eq] at sm
  rw [relVal_eq_val_sup_sub M (𝐥 B), G.tensor.val_left, G.dim_eq]
  linear_combination key + sm + s * v

variable (hA : A.FinDeg) (hB : B.FinDeg) (hA' : A'.FinDeg) (hB' : B'.FinDeg)
include hA hB hA' hB'

theorem finDeg_common : (common A B A' B').FinDeg := by unfold common; fin_deg

theorem excess_nonneg : 0 ≤ excess A B A' B' := gap_nonneg (finDeg_common hA hB hA' hB') (by fin_deg)

theorem excess_eq : excess A B A' B' = val A' * ((A ⊔ B).deg - B.deg) + (val (A ⊔ B) - val B) * A'.deg +
    ((1 - val (A ⊔ B)) * (A' ⊓ B').deg - val (A' ⊓ B') * (A ⊔ B).deg) +
    (common A B A' B' ⊓ 𝐥 B).deg - (common A B A' B').deg := by
  have := G.tensor.degree_sup_inf Sub.deg Sub.deg (V := 𝐥 B ⊔ 𝐥 (A ⊔ B) ⊓ 𝐫 A') (by fin_deg) (.top (hA.sup hB)) (hA'.inf hB')
    (le_sup_of_le_right (inf_le_inf_left _ (G.tensor.right_mono inf_le_left)))
    (sup_le (G.tensor.left_mono le_sup_right) inf_le_left)
  rw [map_top, top_inf_eq, deg_left_sup_left_inf_right ⟨le_sup_right, hB, hA.sup hB⟩ hA'] at this
  rw [excess, gap, common_sup, this, G.tensor.deg_left hB]
  simp only [IsNeutral.deg_top, Bundle.val_top, G.dim_eq]
  ring

theorem excess_swap : excess A' B' A B = excess A B A' B' + relVal A B * gap A' B' - relVal A' B' * gap A B := by
  have ne : ∀ m n, IndexRelabelling.odd m ≠ IndexRelabelling.even n := fun m n => by simp; omega
  have e : (G.rename (IndexRelabelling.join _ _ ne)).sub (common A B A' B') = common A' B' A B := by
    simp only [common, map_inf, map_sup, G.left_eq, G.right_eq, G.rename_rename_sub, IndexRelabelling.even_trans_join,
      IndexRelabelling.odd_trans_join]
    ac_rfl
  have d := (G.rename (IndexRelabelling.join _ _ ne)).deg_sub (finDeg_common hA hB hA' hB')
  rw [e] at d
  rw [excess_eq hA hB hA' hB', excess_eq hA' hB' hA hB, d, common_inf, common_inf,
    deg_left_sup_left_inf_right ⟨inf_le_right, hA.inf hB, hB⟩ hB', deg_left_sup_left_inf_right ⟨inf_le_right, hA'.inf hB', hB'⟩ hB,
    eq_sub_of_add_eq (val_sup_add_val_inf A B), eq_sub_of_add_eq (val_sup_add_val_inf A' B')]
  simp only [gap, relVal]
  ring

theorem excess_le (hM : M.FinDeg) (le : M ≤ 𝐥 (A ⊔ B)) (hN : M ≤ common A B A' B')
    (lo : SlopesGE Sub.deg (A ⊓ B) A a) (lo' : SlopesGE Sub.deg ⊥ A' b) (pos : -s ≤ a + b) :
    excess A B A' B' ≤ val A' * ((A ⊔ B).deg - B.deg) + (val (A ⊔ B) - val B) * (A'.deg + s * val A') -
      (M.deg - (M ⊓ 𝐥 B).deg + s * relVal M (𝐥 B)) := by
  have fN := finDeg_common hA hB hA' hB'
  have hinf := common_inf A B A' B'
  have hsup := common_sup A B A' B'
  have AN : 𝐥 A ⊓ 𝐫 A' ≤ common A B A' B' := inf_le_inf le_sup_left le_sup_right
  have TN : 𝐫 (A' ⊓ B') ≤ common A B A' B' :=
    le_inf (le_sup_of_le_right (G.tensor.right_mono inf_le_right)) (le_sup_of_le_right (G.tensor.right_mono inf_le_left))
  have NP : common A B A' B' ≤ 𝐥 B ⊔ 𝐫 A' := inf_le_right
  rw [excess_eq hA hB hA' hB']
  generalize common A B A' B' = N at *
  have h₁ := ((G.tensor.slopesGE lo lo').mono pos).deg_sup (U := M ⊔ N ⊓ 𝐥 B) (by fin_deg) (by
    rw [hinf, map_bot, inf_bot_eq, sup_bot_eq]; exact inf_le_left.trans (le_sup_of_le_right le_sup_left))
  rw [relVal_eq_val_sup_sub] at h₁
  have fX : (𝐥 A ⊓ 𝐫 A' ⊔ (M ⊔ N ⊓ 𝐥 B)).FinDeg := by fin_deg
  set X := 𝐥 A ⊓ 𝐫 A' ⊔ (M ⊔ N ⊓ 𝐥 B)
  have BC : 𝐥 B ≤ 𝐥 (A ⊔ B) := G.tensor.left_mono le_sup_right
  have XN : X ≤ N := sup_le AN (sup_le hN inf_le_left)
  have XC : X ≤ 𝐥 (A ⊔ B) := sup_le (inf_le_left.trans (G.tensor.left_mono le_sup_left)) (sup_le le (inf_le_right.trans BC))
  have KX : N ⊓ 𝐥 B ≤ X := le_sup_of_le_right le_sup_right
  have e₁ : X ⊔ 𝐥 B = 𝐥 B ⊔ 𝐥 (A ⊔ B) ⊓ 𝐫 A' := by
    refine le_antisymm (sup_le ?_ le_sup_left) (sup_le le_sup_right ?_)
    · rw [inf_comm, ← sup_inf_assoc_of_le _ BC]; exact le_inf (XN.trans NP) XC
    · rw [G.tensor.left_sup_inf_right]; exact sup_le_sup le_sup_left inf_le_left
  have e₂ : X ⊓ 𝐥 B = N ⊓ 𝐥 B := le_antisymm (inf_le_inf_right _ XN) (le_inf KX inf_le_right)
  have e₃ : X ⊔ 𝐫 (A' ⊓ B') = N := eq_of_le_of_inf_le_of_le_sup (z := 𝐥 B) (sup_le XN TN) (le_sup_of_le_left KX)
    (by rw [sup_right_comm, e₁, ← hsup]; exact le_sup_left)
  have e₄ : X ⊓ 𝐫 (A' ⊓ B') = 𝐥 (A ⊔ B) ⊓ 𝐫 (A' ⊓ B') := by
    refine le_antisymm (inf_le_inf_right _ XC) (le_inf ?_ inf_le_right)
    rw [G.tensor.left_sup_inf_right]
    exact sup_le (le_sup_of_le_left (inf_le_inf_left _ (G.tensor.right_mono inf_le_left)))
      ((le_inf (inf_le_right.trans TN) inf_le_left).trans KX)
  have e₅ : M ⊓ (N ⊓ 𝐥 B) = M ⊓ 𝐥 B := by rw [← inf_assoc, inf_of_le_left hN]
  have h₂ := IsDegree.supermodular Sub.deg fX (G.tensor.finDeg_right (hA'.inf hB'))
  rw [e₃, e₄, G.tensor.deg_inf (hA.sup hB) (hA'.inf hB'), G.tensor.deg_right (hA'.inf hB'), G.dim_eq] at h₂
  have h₃ := IsDegree.supermodular Sub.deg hM (fN.inf (G.tensor.finDeg_left hB))
  have v₁ := val_sup_add_val_inf X (𝐥 B)
  have v₂ := val_sup_add_val_inf M (N ⊓ 𝐥 B)
  rw [e₅] at h₃ v₂
  rw [e₁, e₂, G.tensor.val_subquotientTensor, relVal_of_ge le_sup_right, G.tensor.val_left] at v₁
  rw [relVal]
  linear_combination h₁ + h₂ + h₃ - s * v₁ - s * v₂

theorem relVal_le_excess (h : 0 ≤ δ) :
    relVal (G.tensor.lat G.o (A'.red δ)) (G.tensor.lat (A.red δ ⊔ B.red δ) G.o ⊔ G.tensor.lat G.o (B'.red δ)) ≤
      (1 - val (A ⊔ B)) * lengthMod δ A' B' + excess A B A' B' := by
  have dis := (G.tensor.distributes_red (Sub.red_mem_Icc h A') (Sub.red_mem_Icc h B') (A ⊔ B)).swap.inf_sup
  simp only [G.tensor.sup_lat, ← G.tensor.red_left, ← G.tensor.red_right] at dis ⊢
  refine (relVal_le_add_inf _ ((𝐥 (A ⊔ B) ⊔ 𝐫 B').red δ) _).trans (add_le_add ?_ ?_)
  · rw [← lengthMod, G.tensor.lengthMod_right_sup h, G.dim_eq]
  refine le_trans ?_ (contact_le_gap (finDeg_common hA hB hA' hB') (G.tensor.finDeg_left hB) h)
  rw [G.tensor.red_sup h, dis, relVal_sup_eq_of_le (inf_le_right.trans le_sup_right), ← relVal_red_sup h, inf_comm,
    ← G.tensor.red_inf h, common_sup, sup_right_comm ((𝐥 A).red δ), ← G.tensor.red_sup h]
  exact relVal_mono (Sub.red_mono (le_sup_of_le_left le_sup_right) _) (sup_le_sup_right (Sub.red_mono inf_le_left _) _)

end FontaineMazurTheory.Local.Kernel
