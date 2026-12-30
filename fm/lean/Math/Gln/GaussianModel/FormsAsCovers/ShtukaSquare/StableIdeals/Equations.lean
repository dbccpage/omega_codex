import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.StableIdeals.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Equations

noncomputable section
namespace FormsAsCovers.Blur.Steady
open GaussianFoundations.Laurent QuaternionForms Filter Topology Image
open Grand.Variety (late ev od commute_evenEmbedding_oddEmbedding)
open FormsAsCovers.Blur.True (termwise)

section
open Grand GaussianFoundations GaussianFoundations.Galois Diagonal
variable {L : GaussianFoundations.Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (S : Pair L n) {A : Set (Label n)} {θ ε : ℝ} {f : S.R}

theorem nearly_fastSubsequence (h : S.Nearly A θ ε f) : ∀ᶠ j in fast, S.Nearly A θ ε (fastSubsequence j f) := by
  obtain ⟨z, rfl⟩ := UltraPower.mk_surjective late f
  rw [Pair.nearly_mk] at h
  have : ∀ᶠ j in fast, ∀ δ > 0, ∃ η ≤ δ, ∀ᶠ m in late, S.Vanishes A (θ - η) (ε + η) (z (j m)) := Model.eventually_pos
    (fun δ p => (eventually_fast (p := fun _ i => S.Vanishes A (θ - δ) (ε + δ) (z i)) (.of_forall fun _ => h δ p)).mono fun _ h => ⟨δ, le_rfl, h⟩)
    fun _ _ _ l => Exists.imp fun _ => And.imp_left l.trans'
  filter_upwards [jump_mk fun _ => z, this] with j e k
  rw [fastSubsequence, e]
  exact Pair.nearly_mk.2 fun δ p => let ⟨η, l, h⟩ := k δ p; h.mono fun _ h => h.mono (by linarith) (by linarith)

end

variable {F ι : Type} [OpField F] [Fintype ι] {𝒮 : ℝ × ℝ → AddSubgroup (UltraPower F late)} {B : Space₂ 𝒮} {D : ℝ × ℝ} {𝔞 𝔟 𝔠 : Gens (UltraPower F late)}
  {b : ι → ℝ × ℝ} {P : ι → UltraPower F late} (jumps : HasJumps B)
include jumps

theorem isSteady_setOf {Q : ℝ × ℝ → UltraPower F late → Prop} (h : ∀ D f, Q D f → D ∈ rationalBidegrees ∧ ∀ᶠ j in fast, Q D (fastSubsequence j f)) :
    IsSteady 𝒮 {p | p.2 ∈ 𝒮 p.1 ∧ Q p.1 p.2} := fun _ m => ⟨(h _ _ m.2).1, m.1, (jumps.mem (h _ _ m.2).1 fun _ => m.1).and (h _ _ m.2).2⟩

theorem tendsto_image (h : IsAlgebra 𝒮) (mem : ∀ l, P l ∈ 𝒮 (b l)) {g : ℕ → F →ₒ F} (keeps : ∀ m, B.Keeps (UltraPower.map late (g m)).toRingHom)
    (keeps' : B.Keeps (termwise g).toRingHom) (rat : D ∈ rationalBidegrees) (rat' : ∀ l, b l ∈ rationalBidegrees) (x : IsSteady 𝒮 𝔞) (y : IsSteady 𝒮 𝔟) (z : IsSteady 𝒮 𝔠) :
    let val (P) (γ : UltraPower F late → _) := ((B.even h).image (B.odd b P) (Prod.map id γ '' 𝔞) (Prod.map id γ '' 𝔟) (Prod.map id γ '' 𝔠) D).toReal
    ∀ᶠ j in fast, Tendsto (fun m => val P (UltraPower.map late (g m))) late (𝓝 (val (fastSubsequence j <| P ·) (termwise g))) := by
  intro val
  have ext {P : ι → _} (mem : ∀ l, P l ∈ 𝒮 (b l)) : ∀ l : Option ι, l.elim 1 P ∈ 𝒮 (l.elim 0 b) := Option.rec h.one_mem mem
  let ℓ (P : ι → _) (γ) (𝔞 : Gens (UltraPower F late)) := len B (products (·.elim 0 b) (·.elim 1 P) γ fun (l : Option ι) (p : Set.Elem (l.elim 𝔞 fun _ => 𝔠)) => p.1) D
  have eq {P} (mem : ∀ l, P l ∈ 𝒮 (b l)) {γ : _ →ₒ _} (k : B.Keeps γ.toRingHom) : val P γ = ℓ P γ (𝔟 ∪ 𝔞) - ℓ P γ 𝔟 := by
    let A (X : ℝ × ℝ → Submodule B.Λ B.Amb) (𝔞 : Gens (UltraPower F late)) := ⨆ p ∈ 𝔞, (X (D - p.1)).map (DistribSMul.toLinearMap B.Λ B.Amb (ev (γ p.2)))
    have e (𝔞 : Gens (UltraPower F late)) : row B (products (·.elim 0 b) (·.elim 1 P) γ fun (l : Option ι) (p : Set.Elem (l.elim 𝔞 fun _ => 𝔠)) => p.1) D =
        A B.Γ 𝔞 ⊔ A (B.odd b P) 𝔠 := by
      rw [row, iSup_sigma, iSup_option]
      refine congrArg₂ _ (by simp [A, products, iSup_subtype]) ((iSup_comm (ι' := 𝔠)).trans ?_)
      simp only [A, Space₂.odd, relations, Submodule.map_iSup, iSup_subtype, ← Submodule.map_comp]
      refine iSup_congr fun p => iSup_congr fun _ => iSup_congr fun l => congrArg₂ _ (LinearMap.ext fun ξ => ?_) (congrArg _ (sub_add_eq_sub_sub_swap ..))
      exact (congrArg (· • ξ) (commute_evenEmbedding_oddEmbedding (γ p.2) (P l)).eq.symm).trans (mul_smul ..)
    have fin := row_ne_top (B := B) (products_mem h (ext mem) k (p := fun (l : Option ι) (p : Set.Elem (l.elim (𝔟 ∪ 𝔞) fun _ => 𝔠)) => p.1)
      fun | none, p => (y.union x p p.2).2.1 | some _, p => (z p p.2).2.1) D ⊥
    have union : A B.Γ (𝔟 ∪ 𝔞) = A B.Γ 𝔟 ⊔ A B.Γ 𝔞 := iSup_union
    rw [show ⇑γ.toRingHom = γ from rfl, e, union, sup_right_comm, B.G.sup_left, sup_bot_eq, ENNReal.add_ne_top] at fin
    simp only [ℓ, len]
    rw [e, e, union, sup_right_comm, B.G.sup_left, sup_bot_eq, ENNReal.toReal_add fin.1 fin.2, add_sub_cancel_left]
    simp only [val, Space₂.image, Space₂.ideal, iSup_image]; rfl
  have lim {𝔞} (x : IsSteady 𝒮 𝔞) := tendsto_products h (ext mem) jumps keeps keeps' rat (Option.rec (zero_mem _) rat') (𝔞 := (·.elim 𝔞 fun _ => 𝔠)) (Option.rec x fun _ => z)
  filter_upwards [lim (y.union x), lim y, eventually_all.2 fun l => jumps.mem (rat' l) fun _ => mem l, fastSubsequence_diag (1 : F)] with j a c mem' one
  have : (fun l : Option ι => fastSubsequence j (l.elim 1 P)) = (·.elim 1 (fastSubsequence j <| P ·)) := funext (Option.rec (by simpa using one) fun _ => rfl)
  rw [this] at a c
  simpa only [eq mem (keeps _), eq mem' keeps'] using a.sub c

end FormsAsCovers.Blur.Steady
