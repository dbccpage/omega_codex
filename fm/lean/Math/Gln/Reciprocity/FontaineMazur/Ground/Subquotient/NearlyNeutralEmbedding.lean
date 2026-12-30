import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Existence
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.LatticeAmplification
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.DualSubquotient
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Opposite
import Gln.Reciprocity.FontaineMazur.Ground.Limit.CopiesInLimit

noncomputable section

open Filter Topology MetricLattice

namespace FontaineMazurTheory

variable {Λ Λ' : DepthSpace}

namespace Scales

variable {ι : Type} (c : Scales ι) {Λs : ι → DepthSpace} {D : c.DepthLimit Λs Λ'} {A : ∀ i, Bundle (Λs i)}
  {G : ∀ i, Ground (Λs i)} {A' : Bundle Λ'} {G' : Ground Λ'}

structure NearlyNeutral (e : ∀ i, Subquotient (A i) (G i).toBundle) : Prop where
  side : (∀ i, (e i).sub ⊥ = ⊥) ∨ ∀ i, (e i).sub ⊤ = ⊤
  shift : ∀ i, (e i).shift = 0
  dim : ∀ i, (A i).dim = 1
  small : Tendsto (fun i => (⊤ : (A i).Sub).deg / c.factor i) c.filter (𝓝 0)

variable {c} {e : ∀ i, Subquotient (A i) (G i).toBundle}

theorem NearlyNeutral.slopesVanish (h : c.NearlyNeutral e) : c.SlopesVanish A := by
  intro ε pos
  filter_upwards [eventually_le_of_tendsto_div h.small pos,
    eventually_ge_of_tendsto_div h.small (neg_neg_of_pos pos)] with i le ge
  refine ⟨ge, fun S hS => le_of_mul_le_mul_left ?_ (e i).ratio_pos⟩
  have h₁ := Bundle.IsNeutral.deg_nonpos ((e i).finDeg_sub.2 hS)
  have h₂ := (e i).deg_sub .top
  rw [(e i).deg_sub hS] at h₁
  rw [h.shift] at h₁ h₂
  rcases h.side with side | side
  · rw [side, Bundle.Sub.deg_bot] at h₁
    linarith [mul_pos (e i).ratio_pos (mul_pos pos (c.factor_pos i))]
  · rw [side, Bundle.IsNeutral.deg_top] at h₂
    linarith [mul_le_mul_of_nonneg_left le (e i).ratio_pos.le]

theorem NearlyNeutral.nonempty_embedding_of_bot (h : c.NearlyNeutral e) (bot : ∀ i, (e i).sub ⊥ = ⊥)
    (M : c.BundleLimit D A A') (L : c.GroundLimit D G G') : Nonempty (Embedding A' G'.toBundle) := by
  obtain ⟨ε, pos, small, -⟩ := c.exists_diagonal_pos (p := fun _ _ => True) (by simp)
  exact (NearEmbedding.exists_embedding
    (fun i => (Ground.nonempty_nearEmbedding (e i) (bot i) (h.shift i) (h.dim i) (pos i)).some) M L.toBundleLimit
    (by simpa using small.const_mul 4) h.dim (fun i => (G i).dim_eq) (by simpa using h.small)).nonempty

theorem NearlyNeutral.isTame (h : c.NearlyNeutral e) : c.IsTame A := h.slopesVanish.isTame (.of_forall fun i => (h.dim i).le)

theorem NearlyNeutral.nonempty_embedding (h : c.NearlyNeutral e) (M : c.BundleLimit D A A')
    (L : c.GroundLimit D G G') : Nonempty (Embedding A' G'.toBundle) := by
  rcases h.side with bot | top
  · exact h.nonempty_embedding_of_bot bot M L
  have := h.isTame
  choose f _ shift hf using fun i => (e i).exists_dual (A i).dual (G i).dual.toDual
  obtain ⟨M', -⟩ := M.exists_dual (fun i => (A i).dual) A'.dual
  obtain ⟨L', -⟩ := L.exists_dual (fun i => (G i).dual) G'.dual
  have bot (i) : (f i).sub ⊥ = ⊥ := by simpa [top] using hf i ⊤
  have k : c.NearlyNeutral f := ⟨.inl bot, by simp [shift, h.shift], by simp [h.dim],
    by simpa only [fun i => (A i).dual.deg_top, neg_div, neg_zero] using h.small.neg⟩
  obtain ⟨m⟩ := k.nonempty_embedding_of_bot bot M' L'
  exact (m.exists_dual A'.dual.symm G'.dual.toDual.symm).nonempty

end Scales

structure Spread {E : Bundle Λ} (R : E.Sub) (F : Bundle Λ') (φ : DepthHom Λ Λ') where
  sub : E.Sub → F.Sub
  sub_bot : sub ⊥ = ⊥
  sub_self : sub R = ⊤
  sub_inf : ∀ S T, sub (S ⊓ T) = sub S ⊓ sub T
  sub_sup : ∀ {S T}, S ≤ R → T ≤ R → sub (S ⊔ T) = sub S ⊔ sub T
  val_sub : ∀ {S}, S ≤ R → val (sub S) = val S / val R
  lengthMod_sub : ∀ {δ S T}, 0 ≤ δ → S ≤ R → T ≤ R → lengthMod (φ δ) (sub S) (sub T) = lengthMod δ S T / val R
  finDeg_sub : ∀ {S : E.Sub}, S.FinDeg → (sub S).FinDeg
  deg_sub : ∀ {S : E.Sub}, S ≤ R → S.FinDeg → (sub S).deg = S.deg / val R
  slopesLE : ∀ {S' S a}, S ≤ R → SlopesLE Bundle.Sub.deg S' S a → SlopesLE Bundle.Sub.deg (sub S') (sub S) a
  slopesGE : ∀ {S' S a}, S ≤ R → SlopesGE Bundle.Sub.deg S' S a → SlopesGE Bundle.Sub.deg (sub S') (sub S) a

theorem Ground.exists_ground_nonempty_spread (G : Ground Λ) {R : G.Sub} (h : R.DegGE 0) (pos : 0 < val R) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧ Nonempty (Spread R G'.toBundle φ) := by
  obtain ⟨A, e, bot, top, ratio, shift⟩ := exists_subquotient bot_le .bot h.1 pos 0
  have := e.isNeutral_of_degGE shift (bot ▸ ⟨.bot, by simp⟩) (top ▸ h)
  obtain ⟨Λ', D, G', ⟨L⟩⟩ := Scales.ultrapower.exists_limit fun _ => G
  obtain ⟨A', ⟨M⟩⟩ := Scales.ultrapower.exists_bundleLimit D fun _ => A
  have near : Scales.ultrapower.NearlyNeutral (G := fun _ => G) fun _ => e :=
    ⟨.inl fun _ => bot, fun _ => shift, fun _ => by simp [e.dim_eq, bot, top, ratio, pos.ne'], by simp⟩
  obtain ⟨m⟩ := near.nonempty_embedding M L
  have back {S} (le : S ≤ R) : e.sub (e.res S) = S := e.sub_res_of_mem (bot.le.trans bot_le) (le.trans top.ge)
  have best {S : G.Sub} (fin : S.FinDeg) := M.best_constLimit (e.finDeg_res fin)
  refine ⟨Λ', G', D.hom, L.isIteratedLimit_of_one_le_factor fun _ => le_rfl, ⟨fun S => m.sub (M.old (e.res S)), by simp, by simp [← top],
    fun S T => by simp [e.res_inf (bot.le.trans bot_le)], fun hS _ => by simp [e.res_sup (hS.trans top.ge)],
    fun {S} le => ?_, fun {δ S T} hδ hS hT => ?_, fun fin => m.finDeg_sub (best fin).finDeg, fun {S} le fin => ?_,
    fun {S' S a} le k => m.slopesLE (f := Bundle.Sub.deg) ?_, fun {S' S a} le k => m.slopesGE (f := Bundle.Sub.deg) ?_⟩⟩
  · rw [eq_div_iff pos.ne', mul_comm]
    simpa [back le, bot, ratio] using (e.val_sub (e.res S)).symm
  · rw [m.lengthMod_sub]
    refine Scales.eq_of_tendsto_div ((M.subLim_constLimit _).tendsto_lengthMod (M.subLim_constLimit _) (D.lim_const (fun _ => rfl) δ))
      (.of_forall fun _ => ?_)
    rw [Scales.ultrapower_factor, mul_one, eq_div_iff pos.ne', mul_comm, ← ratio, ← e.lengthMod_sub hδ, back hS, back hT]
  · rw [m.deg_sub (best fin).finDeg]
    refine (best fin).deg_eq (.of_forall fun _ => ?_)
    rw [Scales.ultrapower_factor, mul_one, eq_div_iff pos.ne', mul_comm]
    simpa [back le, bot, ratio, shift] using (e.deg_sub (e.finDeg_res fin)).symm
  · exact (best k.finDeg_right).slopesLE (M.subLim_constLimit _) (.of_forall fun _ =>
      e.slopesLE_iff.2 (by simpa [back le, back (k.le.trans le), shift] using k))
  · exact (best k.finDeg_left).slopesGE (M.subLim_constLimit _) (.of_forall fun _ =>
      e.slopesGE_iff.2 (by simpa [back le, back (k.le.trans le), shift] using k))

end FontaineMazurTheory
