import Gln.Reciprocity.FontaineMazur.Extension.TwoFrames
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Existence
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Semicontinuity
import Gln.Reciprocity.FontaineMazur.Ground.Slope.SubquotientsAndDuals
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Product
import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces

noncomputable section

open Topology MetricLattice
open Filter hiding map_sup map_inf map_top map_bot

namespace FontaineMazurTheory

open Bundle Scales

variable {Λ Λ' : DepthSpace} {φ : DepthHom Λ Λ'} {η η' : ℝ}

structure Bundle.NearNeutral (F : Bundle Λ) (η : ℝ) : Prop where
  dim_eq : F.dim = 1
  deg_top : (⊤ : F.Sub).deg = 0
  excess : slopeExcess Sub.deg (⊥ : F.Sub) ⊤ 0 ≤ η

namespace Bundle.NearNeutral

variable {E F P : Bundle Λ}

theorem nonneg (h : F.NearNeutral η) : 0 ≤ η := slopeExcess_nonneg.trans h.excess

theorem mono (h : F.NearNeutral η) (le : η ≤ η') : F.NearNeutral η' := ⟨h.1, h.2, h.3.trans le⟩

theorem deg_le (h : F.NearNeutral η) {X : F.Sub} (fin : X.FinDeg) : X.deg ≤ η := by
  simpa using (le_slopeExcess Sub.deg 0 fin bot_le le_top).trans h.excess

theorem isNeutral (h : F.NearNeutral 0) : F.IsNeutral := ⟨h.deg_top, h.deg_le⟩

theorem deg_left (h : F.NearNeutral η) (t : Tensor E F P) {S : E.Sub} (fin : S.FinDeg) :
    (t.left S).deg = S.deg := by
  simpa [h.dim_eq, h.deg_top] using t.deg_inf fin .top

theorem tensor (h : E.NearNeutral η) (h' : F.NearNeutral η') (t : Tensor E F P) : P.NearNeutral (η + η') where
  dim_eq := by simp [t.dim_eq, h.dim_eq, h'.dim_eq]
  deg_top := by simpa [h.deg_top] using h'.deg_left t .top
  excess := le_trans (by simpa [h.dim_eq, h'.dim_eq] using t.slopeExcess_le Sub.deg Sub.deg .bot_top .bot_top 0 0)
    (add_le_add h.excess h'.excess)

theorem isTame {Λs : ℕ → DepthSpace} {F : ∀ n, Bundle (Λs n)} {η : ℕ → ℝ} (h : ∀ n, (F n).NearNeutral (η n))
    (hη : Tendsto η ultrapower.filter (𝓝 0)) : ultrapower.IsTame F :=
  SlopesVanish.isTame (fun ε pos => (hη.eventually_le_const pos).mono fun n le =>
    ⟨by simp [(h n).deg_top, pos.le], fun S fin => by simpa using ((h n).deg_le fin).trans le⟩)
    (.of_forall fun n => (h n).dim_eq.le)

end Bundle.NearNeutral

namespace Naming

variable {A B Q E F P : Bundle Λ} {t : Tensor E F P} {e : Subquotient A E} {f : Subquotient B F}
  {g : Subquotient Q P} {t' : Tensor A B Q}

theorem left_res (h : Subquotient.Induces t e f g t') (V : E.Sub) : t'.left (e.res V) = g.res (t.left V) :=
  g.sub_injective <| by
    rw [h.left, g.sub_res, e.sub_res, h.top, h.bot, t.left_sup_inf_right, map_inf, inf_assoc, sup_assoc]

theorem right_res (h : Subquotient.Induces t e f g t') (V : F.Sub) : t'.right (f.res V) = g.res (t.right V) :=
  g.sub_injective <| by
    rw [h.right, g.sub_res, f.sub_res, h.top, h.bot, t.left_inf_right_sup, map_inf, inf_left_comm, sup_left_comm]

theorem val_res (e : Subquotient A E) (S : E.Sub) :
    e.ratio * val (e.res S) = val (S ⊓ e.sub ⊤) - val (S ⊓ e.sub ⊥) := by
  have := val_sup_add_val_inf (S ⊓ e.sub ⊤) (e.sub ⊥)
  rw [← e.sub_res, inf_assoc, ← map_inf, top_inf_eq] at this
  linarith [e.val_sub (e.res S)]

end Naming

namespace NearMap

variable {E : Bundle Λ} {F F' N P : Bundle Λ'} {G : Ground Λ}

theorem excess (b : NearMap φ η E F) {S' S : E.Sub} (h : FinLE S' S) (t : ℝ) :
    slopeExcess Sub.deg (b.sub S') (b.sub S) t ≤ slopeExcess Sub.deg S' S t + η := by
  simpa only [b.lat_o, ← Sub.deg_eq_o_deg] using b.slopeExcess_le E.o h t

theorem finLE (b : NearMap φ η E F) {S' S : E.Sub} (h : FinLE S' S) : FinLE (b.sub S') (b.sub S) :=
  ⟨b.sub_le_sub.2 h.1, b.finDeg_sub h.2, b.finDeg_sub h.3⟩

theorem nearNeutral (b : NearMap φ η G.toBundle F) : F.NearNeutral η where
  dim_eq := by simp [b.dim_eq]
  deg_top := by simpa using b.deg_sub .top
  excess := by simpa [(SlopesLE.of_neutral (E := G.toBundle) .top).slopeExcess_eq] using b.excess .bot_top 0

def refl (E : Bundle Λ) : NearMap (.id Λ) 0 E E :=
  ⟨⟨.id _, .id _, fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, id, fun _ => rfl⟩,
    fun _ _ _ _ _ => (add_zero _).ge⟩

theorem exists_tensor (b : NearMap φ 0 G.toBundle F) (h : N.NearNeutral η) (t : Tensor F N P) :
    ∃ b' : NearMap φ η G.toBundle P, (∀ S, b'.sub S = t.left (b.sub S)) ∧ ∀ Y, b'.lat Y = t.lat (b.lat Y) N.o := by
  have mono : Monotone (t.lat · N.o) := .of_map_inf fun _ _ => t.inf_lat ..
  have sup (Y Z) : t.lat (Y ⊔ Z) N.o = t.lat Y N.o ⊔ t.lat Z N.o := by
    refine (eq_of_le_of_val_le (mono.le_map_sup Y Z) ?_).symm
    have := val_sup_add_val_inf (t.lat Y N.o) (t.lat Z N.o)
    simp only [← t.inf_lat, t.val_lat, h.dim_eq] at this ⊢
    linarith [val_sup_add_val_inf Y Z]
  refine ⟨⟨⟨t.left.comp b.sub, ⟨⟨fun Y => t.lat (b.lat Y) N.o, by simp [sup]⟩, by simp [t.inf_lat]⟩,
    by simp [h.dim_eq], by simp [h.dim_eq], by simp, by simp, by simp [t.cut_left, b.lat_cut],
    fun fin => t.finDeg_left (b.finDeg_sub fin), fun fin => (h.deg_left t (b.finDeg_sub fin)).trans (b.deg_sub fin)⟩,
    fun Y S' S le a => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  have := t.slopeExcess_le (b.lat Y).deg Sub.deg (b.finLE le) .bot_top a 0
  simp only [map_top, map_bot, inf_top_eq, inf_bot_eq, sup_bot_eq, add_zero, val_top, val_bot, h.dim_eq, b.val_sub] at this
  have one : val S - val S' ≤ 1 := by
    linarith [CompleteMetricLattice.val_nonneg S', (val_mono (le_top (a := S))).trans_eq G.dim_eq]
  exact this.trans (by linarith [b.slopeExcess_le Y le a, (mul_le_of_le_one_left slopeExcess_nonneg one).trans h.excess])

theorem exists_factor (b : NearMap φ η E F) (m : Embedding F' F) (hs : ∀ S, ∃ V, m.sub V = b.sub S)
    (hl : ∀ Y, ∃ Z, m.lat Z = b.lat Y) :
    ∃ b' : NearMap φ η E F', (∀ S, m.sub (b'.sub S) = b.sub S) ∧ ∀ Y, m.lat (b'.lat Y) = b.lat Y := by
  choose f hf using hs
  choose g hg using hl
  have i := m.isometry_sub.injective
  have j := m.isometry_lat.injective
  have fin {S : E.Sub} (h : S.FinDeg) : (f S).FinDeg := m.finDeg_sub_iff.1 (hf S ▸ b.finDeg_sub h)
  refine ⟨⟨⟨⟨⟨⟨f, fun _ _ => i (by simp [hf])⟩, fun _ _ => i (by simp [hf])⟩, i (by simp [hf]), i (by simp [hf])⟩,
    ⟨⟨g, fun _ _ => j (by simp [hg])⟩, fun _ _ => j (by simp [hg])⟩,
    fun S => (m.val_sub (f S)).symm.trans (by rw [hf, b.val_sub]),
    fun Y => (m.val_lat (g Y)).symm.trans (by rw [hg, b.val_lat]), j (by simp [hg]), fun _ _ => j (by simp [hg]),
    fun _ _ _ => j (by simp [hf, hg, m.lat_cut, b.lat_cut]), fin,
    fun h => (m.deg_sub (fin h)).symm.trans (by rw [hf, b.deg_sub h])⟩, fun Y S' S le a => ?_⟩, hf, hg⟩
  have := m.slopeExcess_sub (g Y).deg ⟨m.sub_le_sub.1 (by simpa [hf] using le.1), fin le.2, fin le.3⟩ a
  rw [hf, hf, hg] at this
  exact this.ge.trans (b.slopeExcess_le Y le a)

theorem exists_piece {F Q : Bundle Λ} (f : Subquotient F G.toBundle) (h : F.NearNeutral η)
    (g : Subquotient Q G.toBundle) (bot : g.sub ⊥ = G.tensor.right (f.sub ⊥))
    (top : g.sub ⊤ = G.tensor.right (f.sub ⊤)) (ratio : g.ratio = f.ratio) (shift : g.shift = f.shift) :
    ∃ b : NearMap (.id Λ) η G.toBundle Q,
      (∀ S, b.sub S = g.res (G.tensor.left S)) ∧ ∀ Y, b.lat Y = g.lat (G.tensor.lat Y G.o) := by
  obtain ⟨t, ht⟩ := Subquotient.IsProduct.exists_induces (t := G.tensor) (e := .refl _) (f := f) (g := g)
    ⟨by simpa, by simpa, by simpa, by simpa⟩
  obtain ⟨b, hs, hl⟩ := (refl G.toBundle).exists_tensor h t
  exact ⟨b, fun S => (hs S).trans (Naming.left_res ht S), fun Y => by rw [hl, ← ht.lat, f.lat_o]; rfl⟩

theorem exists_limit {Λs : ℕ → DepthSpace} {φ : ∀ n, DepthHom Λ (Λs n)} {η : ℕ → ℝ} {F : ∀ n, Bundle (Λs n)}
    (b : ∀ n, NearMap (φ n) (η n) E (F n)) (hη : Tendsto η ultrapower.filter (𝓝 0))
    {D : ultrapower.DepthLimit Λs Λ'} (A : ultrapower.BundleLimit D F F') :
    ∃ b' : NearMap (D.homOf φ) 0 E F', (∀ S, A.SubLim (fun n => (b n).sub S) (b'.sub S)) ∧
      ∀ Y, A.LatLim (fun n => (b n).lat Y) (b'.lat Y) := by
  have hδ (δ) : D.Lim (fun n => φ n δ) (D.homOf φ δ) := by simpa using D.lim_homOf φ δ
  have hs (S) : ∃ S', A.SubLim (fun n => (b n).sub S) S' := BundleLimit.HasLim.of_approx_degGE fun ε pos => by
    obtain ⟨T, fin, near⟩ := E.dense_finDeg.exists_dist_lt S pos
    exact ⟨T.deg, .of_forall fun n => ⟨_, (b n).degGE_sub ⟨fin, by simp⟩, by simpa using near.le⟩⟩
  have hl (Y : E.Lat) : ∃ Y', A.LatLim (fun n => (b n).lat Y) Y' :=
    have ⟨δ, h⟩ := Y.exists_boundedBy
    A.lat_exists_lim (hδ δ) (.of_forall fun n => (b n).boundedBy_lat h)
  choose f hf using hs
  choose g hg using hl
  have best {S : E.Sub} (fin : S.FinDeg) : A.Best (fun n => (b n).sub S) (f S) := by
    refine (hf S).best_of_forall_le (.of_forall fun n => (b n).finDeg_sub fin) fun ε pos => ?_
    have pos : 0 < ε / 4 := by positivity
    obtain ⟨t, h₁, h₂⟩ := (((tendsto_slopeExcess Sub.deg (.top fin)).eventually_le_const pos).and
      (tendsto_neg_atTop_atBot.eventually ((tendsto_slopeDeficit Sub.deg (.bot fin)).eventually_le_const pos))).exists
    refine ⟨t, (hη.eventually_le_const pos).mono fun n le X hX => ?_⟩
    have fin' := (b n).finDeg_sub fin
    have := deg_le_add_slopeExcess Sub.deg (-t) t (.bot fin') (.top fin') hX bot_le le_top
    have e₁ := (b n).excess (.top fin) t
    have e₂ := (b n).excess (.bot fin) (-t)
    rw [slopeDeficit_eq _ (.bot ‹_›)] at this h₂
    simp only [map_top, map_bot, val_bot, Sub.deg_bot, (b n).val_sub, (b n).deg_sub fin, ultrapower_factor,
      dist_eq_relVal_add_relVal] at this h₂ e₁ e₂ ⊢
    linarith
  refine ⟨⟨⟨⟨⟨⟨f, fun S T => (hf _).eq ((hf S).sup (hf T)) (by simp)⟩, fun S T => (hf _).eq ((hf S).inf (hf T)) (by simp)⟩,
    (hf _).eq .top (by simp), (hf _).eq .bot (by simp)⟩,
    ⟨⟨g, fun Y Z => (hg _).eq ((hg Y).sup (hg Z)) (by simp)⟩, fun Y Z => (hg _).eq ((hg Y).inf (hg Z)) (by simp)⟩,
    fun S => (hf S).val_eq (by simp), fun Y => eq_of_tendsto_div (hg Y).tendsto_val (by simp), (hg _).eq .o (by simp),
    fun δ Y => (hg _).eq ((hg Y).vadd (hδ δ)) (by simp),
    fun S Y Z => (hg _).eq ((hf S).cut (hg Y) (hg Z)) (by simp [BundleMap.lat_cut]), fun h => (best h).finDeg,
    fun h => (best h).deg_eq (by simp [BundleMap.deg_sub _ h])⟩, fun Y S' S le a => ?_⟩, hf, hg⟩
  exact ((hg Y).degLim.slopeExcess_le (best le.3) (hf S') tendsto_const_nhds (hη.const_add _)
    (.of_forall fun n => ⟨(b n).finLE le, by simpa using (b n).slopeExcess_le Y le a⟩)).2

end NearMap

end FontaineMazurTheory
