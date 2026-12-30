import Gln.Reciprocity.FontaineMazur.Extension.Metric.ThinSubquotientFrames
import Gln.Reciprocity.FontaineMazur.Extension.Metric.Nets
import Gln.Reciprocity.FontaineMazur.Extension.Metric.CompactSpace
import Gln.Reciprocity.FontaineMazur.Extension.Scalars

open MeasureTheory Set MetricLattice Topology

namespace FontaineMazurTheory

open Naming

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {μ : Measure ℝ} {D : Grading G.Sub μ} {ι : Type}

theorem Naming.Pair.exists_marked {close : Set (ι × ℝ)} {nets} (P₀ : Pair D close nets) (hD : G.IsDistance D)
    (pos : 0 < val P₀.s.fst) : ∃ (Λ' : DepthSpace) (φ : DepthHom Λ Λ'), Nonempty (Marked D close nets φ 0 1) := by
  let B : Set ℝ := {p | ∀ (P : Pair D close nets) V' V W' W, FinLE V' V → FinLE W' W → P.Linear V' → P.Linear V →
    P.Linear W' → P.Linear W → block G.tensor P.s.fst V' V W' W ≤ p * ((val V - val V') * (val W - val W'))}
  have one : 1 ∈ B := fun P _ _ _ _ hV hW a b c d => (block_le (G.left_eq ▸ a.left) (G.left_eq ▸ b.left)
    (G.right_eq ▸ c.right) (G.right_eq ▸ d.right) hV.1 hW.1).trans (one_mul _).ge
  have low (p) (h : p ∈ B) : val P₀.s.fst ≤ p := by
    have bot : P₀.Linear ⊥ := by constructor <;> simp [Splitting.splits_bot]
    have top : P₀.Linear ⊤ := by constructor <;> simp [Splitting.splits_top]
    simpa [block] using h P₀ _ _ _ _ .bot_top .bot_top bot top bot top
  have closed : IsClosed B := by
    simp only [B, setOf_forall]
    iterate 11 refine isClosed_iInter fun _ => ?_
    exact isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨p, max, least⟩ : ∃ p, IsLeast B p := ⟨_, closed.isLeast_csInf ⟨1, one⟩ ⟨_, low⟩⟩
  have key {η : ℝ} (pos : 0 < η) : Nonempty (Marked D close nets (.id Λ) (η + η) p) := by
    have : ¬∀ _, _ := fun h : p - (η + η) ∈ B => by linarith [least h]
    push Not at this
    obtain ⟨P, V', V, W', W, hV, hW, v', v, w', w, lt⟩ := this
    obtain ⟨K, hK⟩ := P.exists_isLinear hD
    let f (V W : G.Sub) := val (G.tensor.left V ⊓ G.tensor.right W ⊓ P.s.fst) - (p - (η + η)) * (val V * val W)
    obtain ⟨A, a, hA, a₀, a₁, lt⟩ := exists_thin (K.comap (G.rename IndexRelabelling.odd)) (g := fun V => f V W - f V W') (by fun_prop) hV
      (hK.right_mem.2 v') (hK.right_mem.2 v) (by simp only [f, block] at lt ⊢; linarith) pos
    obtain ⟨B, b, hB, b₀, b₁, lt⟩ := exists_thin (K.comap (G.rename IndexRelabelling.odd)) (g := fun W => f (a.sub ⊤) W - f (a.sub ⊥) W)
      (by fun_prop) hW (hK.right_mem.2 w') (hK.right_mem.2 w) (by linarith) pos
    refine P.nonempty_marked hD a b hA hB (hK.right_mem.1 a₀) (hK.right_mem.1 a₁) (hK.right_mem.1 b₀) (hK.right_mem.1 b₁)
      (max P.push) ?_
    simp only [f, block, ratio_eq a hA.dim_eq, ratio_eq b hB.dim_eq] at lt ⊢
    linarith
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Scales.ultrapower_le
  obtain ⟨Λ', φ, ⟨F⟩⟩ := Marked.exists_limit (close := close) (nets := nets) (add_zero (0 : ℝ) ▸ lim.add lim)
    (fun _ => (key Nat.one_div_pos_of_nat).some) (fun _ h => .of_forall fun _ => h) fun _ h => .of_forall fun _ => h
  exact ⟨Λ', φ, F.nonempty_restrict (pos.trans_le (low p max))⟩

def Naming.DenseFamilyDistances.map (R : DenseFamilyDistances D ι) {G' : Ground Λ'} {φ} (e : G.Extension G' φ) : DenseFamilyDistances (D.read e.sub) ι where
  r k := (R.r k).read e.sub
  degGE k _ hA := e.degGE_sub (R.degGE k hA)
  commute k l _ hB := (R.commute k l hB).read _ _
  upper k a b := by simpa using e.sub_le_sub.2 (R.upper k a b)
  lower k a b := by simpa using e.sub_le_sub.2 (R.lower k a b)
  net ε pos := (R.net ε pos).imp fun N h => by simpa [Function.comp_def] using congrArg e.sub h

theorem Ground.IsDistance.exists_extension (h : G.IsDistance D) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ') (e : G.Extension G' φ),
      G'.SplitPlaces ∧ Nonempty (G'.Position fun C => e.sub (D C)) := by
  obtain ⟨close, nets, hc, hn, pairs⟩ := exists_pairs h
  choose P pos using pairs
  choose Λs φs F using fun n => (P n).exists_marked h (pos n)
  obtain ⟨Λ₁, φ, ⟨F⟩⟩ := Marked.exists_limit (close := {x | 0 < x.2}) (nets := {x | ∀ᶠ n in Filter.atTop, x ∈ nets n})
    tendsto_const_nhds (fun n => (F n).some) (fun x => hc x.1 x.2) fun _ h => h
  obtain ⟨G₁, e, ⟨R⟩⟩ := F.exists_denseFamilyDistances h hn
  obtain ⟨Λ₂, G₂, ψ, e', split, -⟩ := G₁.exists_extension_splitPlaces
  exact ⟨Λ₂, G₂, _, e.trans e', split, (R.map e').nonempty_position⟩

end FontaineMazurTheory
