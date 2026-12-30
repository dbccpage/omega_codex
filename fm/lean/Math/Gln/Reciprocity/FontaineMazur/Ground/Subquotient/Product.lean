import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Existence
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.TensorKernel
import Gln.Reciprocity.FontaineMazur.Ground.Defs

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Subquotient

variable {Λ : DepthSpace} {A B Q E F P : Bundle Λ}

structure IsProduct (t : Tensor E F P) (e : Subquotient A E) (f : Subquotient B F) (g : Subquotient Q P) : Prop where
  ratio : g.ratio = e.ratio * f.ratio
  shift : g.shift = e.shift + f.shift
  bot : g.sub ⊥ = t.left (e.sub ⊥) ⊓ t.right (f.sub ⊤) ⊔ t.left (e.sub ⊤) ⊓ t.right (f.sub ⊥)
  top : g.sub ⊤ = t.left (e.sub ⊤) ⊓ t.right (f.sub ⊤)

structure Induces (t : Tensor E F P) (e : Subquotient A E) (f : Subquotient B F) (g : Subquotient Q P)
    (t' : Tensor A B Q) : Prop extends IsProduct t e f g where
  left : ∀ X, g.sub (t'.left X) = t.left (e.sub X) ⊓ t.right (f.sub ⊤) ⊔ t.left (e.sub ⊤) ⊓ t.right (f.sub ⊥)
  right : ∀ X, g.sub (t'.right X) = t.left (e.sub ⊥) ⊓ t.right (f.sub ⊤) ⊔ t.left (e.sub ⊤) ⊓ t.right (f.sub X)
  lat : ∀ Y Z, t'.lat (e.lat Y) (f.lat Z) = g.lat (t.lat Y Z)

theorem finLE_sub_sub (e : Subquotient A E) {X X' : A.Sub} (h : X.FinDeg) (h' : X'.FinDeg) (le : X ≤ X') :
    FinLE (e.sub X) (e.sub X') := ⟨by simpa, by simpa, by simpa⟩

theorem lat_eq_of_vol_eq (e : Subquotient A E) {Y Z : E.Lat} (le : Z ≤ Y) (h : Z.vol (e.sub ⊤) = Y.vol (e.sub ⊤)) :
    e.lat Z = e.lat Y :=
  eq_of_le_of_val_le (e.lat_mono le) <| le_of_mul_le_mul_left (by rw [val_lat, val_lat, h]; gcongr) e.ratio_pos

namespace IsProduct

open Bundle

variable {t : Tensor E F P} {e : Subquotient A E} {f : Subquotient B F} {g : Subquotient Q P}
  (h : IsProduct t e f g) {X X' : A.Sub} {U U' : B.Sub}

include h

theorem swap : IsProduct t.swap f e g :=
  ⟨h.ratio.trans (mul_comm ..), h.shift.trans (add_comm ..), by simp [h.bot, inf_comm, sup_comm],
    h.top.trans (inf_comm ..)⟩

theorem exists_left : ∃ l : BoundedLatticeHom A.Sub Q.Sub, ∀ X,
    g.sub (l X) = t.left (e.sub X) ⊓ t.right (f.sub ⊤) ⊔ t.left (e.sub ⊤) ⊓ t.right (f.sub ⊥) := by
  have eq (X) := t.kernel_eq_inf (e.sub_le_top X) (f.sub_le_top ⊥)
  choose l hl using fun X => g.exists_sub_eq
    (h.bot.trans_le (sup_le_sup_right (inf_le_inf_right _ (t.left_mono (e.bot_le_sub X))) _))
    ((eq X).trans_le (inf_le_left.trans h.top.ge))
  refine ⟨⟨⟨⟨l, fun X X' => g.sub_injective ?_⟩, fun X X' => g.sub_injective ?_⟩, g.sub_injective ?_,
    g.sub_injective ((hl _).trans h.bot.symm)⟩, hl⟩
  · rw [map_sup, hl, hl, hl, map_sup e.sub, t.left_sup_inf_right, sup_sup_distrib_right]
  · dsimp only
    rw [map_inf, hl, hl, hl, eq, eq, eq, map_inf e.sub, t.left_inf_sup_right, inf_inf_distrib_left]
  · exact (hl _).trans ((sup_of_le_left (inf_le_inf_left _ (t.right_mono (f.sub_le_top _)))).trans h.top.symm)

def left : BoundedLatticeHom A.Sub Q.Sub := h.exists_left.choose

theorem sub_left (X : A.Sub) :
    g.sub (h.left X) = t.left (e.sub X) ⊓ t.right (f.sub ⊤) ⊔ t.left (e.sub ⊤) ⊓ t.right (f.sub ⊥) :=
  h.exists_left.choose_spec X

theorem sub_right (U : B.Sub) :
    g.sub (h.swap.left U) = t.left (e.sub ⊥) ⊓ t.right (f.sub ⊤) ⊔ t.left (e.sub ⊤) ⊓ t.right (f.sub U) := by
  simp [sub_left, inf_comm, sup_comm]

theorem sub_sup (X : A.Sub) (U : B.Sub) : g.sub (h.left X ⊔ h.swap.left U) =
    t.left (e.sub X) ⊓ t.right (f.sub ⊤) ⊔ t.left (e.sub ⊤) ⊓ t.right (f.sub U) := by
  rw [map_sup, h.sub_left, h.sub_right, sup_sup_sup_comm, ← t.left_sup_inf_right, ← t.left_inf_right_sup,
    sup_of_le_left (e.bot_le_sub X), sup_of_le_right (f.bot_le_sub U)]

theorem sub_inf (X : A.Sub) (U : B.Sub) :
    g.sub (h.left X ⊓ h.swap.left U) = g.sub ⊥ ⊔ t.left (e.sub X) ⊓ t.right (f.sub U) := by
  rw [inf_comm, map_inf, h.sub_left, h.sub_right,
    ← inf_sup_assoc_of_le _ (le_sup_of_le_right (inf_le_inf_left _ (t.right_mono (f.bot_le_sub U)))),
    t.kernel_inf_product (e.bot_le_sub X) (e.sub_le_top X) (f.sub_le_top U) le_rfl, sup_right_comm, h.bot]

theorem bot_inf (X : A.Sub) (U : B.Sub) : g.sub ⊥ ⊓ (t.left (e.sub X) ⊓ t.right (f.sub U)) =
    t.left (e.sub ⊥) ⊓ t.right (f.sub U) ⊔ t.left (e.sub X) ⊓ t.right (f.sub ⊥) := by
  rw [h.bot, t.kernel_inf_product] <;> simp

theorem val_inf (X : A.Sub) (U : B.Sub) : val (h.left X ⊓ h.swap.left U) = val X * val U := by
  have := val_sup_add_val_inf (g.sub ⊥) (t.left (e.sub X) ⊓ t.right (f.sub U))
  rw [← h.sub_inf, g.val_sub, h.bot_inf, t.val_inf_sup_inf, t.val_inf, inf_of_le_left (e.bot_le_sub X),
    inf_of_le_right (f.bot_le_sub U), e.val_sub X, f.val_sub U, h.ratio] at this
  exact mul_left_cancel₀ (mul_pos e.ratio_pos f.ratio_pos).ne' (by linarith)

theorem finDeg_left (hX : X.FinDeg) : (h.left X).FinDeg := by
  rw [← g.finDeg_sub, sub_left]
  exact (t.finLE (e.finLE_sub_sub hX .top le_top) (f.finLE_sub_sub .bot .top le_top)).2

theorem continuous_left : Continuous h.left := by
  rw [(Induced.isUniformInducing_of_dist g.ratio_pos g.dist_sub).isInducing.continuous_iff]
  simp only [Function.comp_def, sub_left]; fun_prop

variable (Y Y' : E.Lat) (Z : F.Lat)

theorem deg_bot_sup (hX : X.FinDeg) (hU : U.FinDeg) :
    (t.lat Y Z).deg (g.sub ⊥ ⊔ t.left (e.sub X) ⊓ t.right (f.sub U)) = (t.lat Y Z).deg (g.sub ⊥) +
      ((val (f.sub U) - val (f.sub ⊥)) * (Y.deg (e.sub X) - Y.deg (e.sub ⊥)) +
        (val (e.sub X) - val (e.sub ⊥)) * (Z.deg (f.sub U) - Z.deg (f.sub ⊥))) := by
  rw [h.bot, t.lat_deg_kernel_sup] <;> apply finLE_sub_sub <;> simp [hX, hU]

theorem deg_inf (hX : X.FinDeg) (hU : U.FinDeg) : (g.lat (t.lat Y Z)).deg (h.left X ⊓ h.swap.left U) =
    val U * (e.lat Y).deg X + val X * (f.lat Z).deg U := by
  have := h.deg_bot_sup Y Z hX hU
  rw [← h.sub_inf, g.lat_deg_sub _ ((h.finDeg_left hX).inf (h.swap.finDeg_left hU)), e.lat_deg_sub _ hX,
    f.lat_deg_sub _ hU, e.val_sub X, f.val_sub U, h.val_inf, h.ratio, h.shift] at this
  exact mul_left_cancel₀ (mul_pos e.ratio_pos f.ratio_pos).ne' (by linarith)

theorem deg_sup (hX : X.FinDeg) (hU : U.FinDeg) :
    (g.lat (t.lat Y Z)).deg (h.left X ⊔ h.swap.left U) + (g.lat (t.lat Y Z)).deg (h.left X ⊓ h.swap.left U) =
      (g.lat (t.lat Y Z)).deg (h.left X) + (g.lat (t.lat Y Z)).deg (h.swap.left U) := by
  have l := h.finDeg_left hX
  have r := h.swap.finDeg_left hU
  have kernel {X : A.Sub} {U : B.Sub} (hX : X.FinDeg) (hU : U.FinDeg) :=
    t.degree_sub Y.deg Z.deg (e.finLE_sub_sub hX .top le_top) (f.finLE_sub_sub hU .top le_top)
  have : (t.lat Y Z).deg (g.sub (h.left X ⊔ h.swap.left U)) + (t.lat Y Z).deg (g.sub (h.left X ⊓ h.swap.left U)) =
      (t.lat Y Z).deg (g.sub (h.left X)) + (t.lat Y Z).deg (g.sub (h.swap.left U)) := by
    rw [h.sub_sup, h.sub_inf, h.deg_bot_sup Y Z hX hU, h.sub_left, h.sub_right, h.bot]
    linarith [kernel hX hU, kernel hX .bot, kernel .bot hU, kernel .bot .bot]
  rw [g.lat_deg_sub _ l, g.lat_deg_sub _ r, g.lat_deg_sub _ (l.sup r), g.lat_deg_sub _ (l.inf r)] at this
  refine mul_left_cancel₀ g.ratio_pos.ne' ?_
  linear_combination this - g.ratio * g.shift * val_sup_add_val_inf (h.left X) (h.swap.left U)

theorem slopesLE {a b : ℝ} (hX : SlopesLE (e.lat Y).deg X' X a) (hU : SlopesLE (f.lat Z).deg U' U b) :
    SlopesLE (g.lat (t.lat Y Z)).deg (h.left X' ⊓ h.swap.left U ⊔ h.left X ⊓ h.swap.left U')
      (h.left X ⊓ h.swap.left U) (a + b) := by
  rw [g.lat_slopesLE_iff, map_sup, h.sub_inf, h.sub_inf, h.sub_inf, ← sup_sup_distrib_left, h.shift, add_add_add_comm]
  refine (t.lat_slopesLE (e.lat_slopesLE_iff.1 hX) (f.lat_slopesLE_iff.1 hU)).sup_left_of_modular (by simp) ?_ ?_ <;>
    rw [h.bot_inf]
  · exact sup_le_sup (inf_le_inf_right _ (t.left_mono (e.bot_le_sub _)))
      (inf_le_inf_left _ (t.right_mono (f.bot_le_sub _)))
  · linarith [h.deg_bot_sup Y Z hX.3 hU.3,
      t.degree_sub Y.deg Z.deg (e.finLE_sub_sub .bot hX.3 bot_le) (f.finLE_sub_sub .bot hU.3 bot_le)]

theorem vol_left (X : A.Sub) :
    (g.lat (t.lat Y Z)).vol (h.left X) = B.dim * (e.lat Y).vol X + val X * val (f.lat Z) := by
  have := h.continuous_left
  refine A.dense_finDeg.induction (P := fun X => (g.lat (t.lat Y Z)).vol (h.left X) =
    B.dim * (e.lat Y).vol X + val X * val (f.lat Z)) (fun X hX => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) X
  have h₁ := h.deg_inf Y Z hX .top
  have h₂ := h.deg_inf E.o F.o hX .top
  simp [Lat.deg] at h₁ h₂
  linarith

theorem val_lat : val (g.lat (t.lat Y Z)) = B.dim * val (e.lat Y) + A.dim * val (f.lat Z) := by
  simpa using h.vol_left Y Z ⊤

theorem lat_cut (X : A.Sub) : g.lat ((t.left (e.sub X) ⊓ t.right (f.sub ⊤)).cut (t.lat Y Z) (t.lat Y' Z)) =
    g.lat (t.lat ((e.sub X).cut Y Y') Z) := by
  refine g.lat_eq_of_vol_eq ((Sub.cut_mono_left inf_le_left _ _).trans (t.cut_left ..).le) ?_
  rw [h.top, Sub.cut_vol_of_ge (inf_le_inf_right _ (t.left_mono (e.sub_le_top X))), ← t.inf_lat]
  simp only [t.vol_inf, Sub.cut_vol_of_ge (e.sub_le_top X)]; ring

theorem relVal_lat : relVal (g.lat (t.lat Y Z)) (g.lat (t.lat Y' Z)) = B.dim * relVal (e.lat Y) (e.lat Y') := by
  rw [relVal_eq_val_sup_sub, relVal_eq_val_sup_sub, g.induced.sup_eq, h.top, h.lat_cut, h.val_lat, h.val_lat,
    e.induced.sup_eq]
  ring

variable {Y Y'}

theorem lat_le (le : e.lat Y ≤ e.lat Y') : g.lat (t.lat Y Z) ≤ g.lat (t.lat Y' Z) := by
  rw [← relVal_eq_zero_iff] at le ⊢; rw [h.relVal_lat, le, mul_zero]

theorem lat_congr (eq : e.lat Y = e.lat Y') : g.lat (t.lat Y Z) = g.lat (t.lat Y' Z) :=
  (h.lat_le Z eq.le).antisymm (h.lat_le Z eq.ge)

theorem lat_inf {W : E.Lat} (eq : e.lat W = e.lat Y ⊓ e.lat Y') :
    g.lat (t.lat W Z) = g.lat (t.lat Y Z) ⊓ g.lat (t.lat Y' Z) := by
  refine eq_of_le_of_val_le (le_inf (h.lat_le Z (eq.trans_le inf_le_left)) (h.lat_le Z (eq.trans_le inf_le_right))) ?_
  have := h.relVal_lat Y Y' Z
  simp only [relVal, h.val_lat, eq] at this ⊢
  linarith

theorem cut_left (X : A.Sub) :
    (h.left X).cut (g.lat (t.lat Y Z)) (g.lat (t.lat Y' Z)) = g.lat (t.lat ((e.sub X).cut Y Y') Z) := by
  refine (eq_of_le_of_val_le ?_ (le_of_eq ?_)).symm
  · rw [← h.lat_cut, ← g.lat_cut, sub_left]; exact g.lat_mono (Sub.cut_mono_left le_sup_left _ _)
  · obtain ⟨W, eq⟩ := e.lat_surjective (e.lat Y ⊓ e.lat Y')
    simp only [Sub.val_cut, ← h.lat_inf Z eq, h.val_lat, h.vol_left, e.lat_cut, eq]; ring

end IsProduct

theorem IsProduct.exists_induces {t : Tensor E F P} {e : Subquotient A E} {f : Subquotient B F}
    {g : Subquotient Q P} (h : IsProduct t e f g) : ∃ t', Induces t e f g t' := by
  have se := e.lat_surjective
  have sf := f.lat_surjective
  obtain ⟨lat, hlat⟩ : ∃ lat : A.Lat → B.Lat → Q.Lat, ∀ Y Z, lat (e.lat Y) (f.lat Z) = g.lat (t.lat Y Z) :=
    ⟨fun a b => g.lat (t.lat (Function.surjInv se a) (Function.surjInv sf b)), fun Y Z =>
      (h.lat_congr _ (Function.surjInv_eq se _)).trans (h.swap.lat_congr Y (Function.surjInv_eq sf _))⟩
  refine ⟨⟨h.left, h.swap.left, h.val_inf, lat, by simpa using hlat E.o F.o, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h.finDeg_left, h.swap.finDeg_left, ?_, ?_, ?_⟩, h, h.sub_left, h.sub_right, hlat⟩ <;>
    simp only [se.forall, sf.forall, ← e.lat_vadd, ← f.lat_vadd, ← e.lat_cut, ← f.lat_cut, e.induced.inf_eq,
      f.induced.inf_eq, hlat]
  exacts [fun Y Y' Z => h.lat_inf Z (e.induced.inf_eq Y Y').symm,
    fun Y Z Z' => h.swap.lat_inf Y (f.induced.inf_eq Z Z').symm, by simp, by simp, h.val_lat,
    fun X _ _ Z => h.cut_left Z X, fun U Y _ _ => h.swap.cut_left Y U, fun Y Z _ _ => h.deg_inf Y Z,
    fun Y Z _ _ => h.deg_sup Y Z, fun Y Z _ _ _ _ _ _ => h.slopesLE Y Z]

theorem exists_product (t : Tensor E F P) (e : Subquotient A E) (f : Subquotient B F) :
    ∃ (Q : Bundle Λ) (g : Subquotient Q P) (t' : Tensor A B Q), Induces t e f g t' := by
  have fin := t.finLE (e.finLE_sub_sub .bot .top le_top) (f.finLE_sub_sub .bot .top le_top)
  obtain ⟨Q, g, bot, top, ratio, shift⟩ :=
    exists_subquotient fin.1 fin.2 fin.3 (mul_pos e.ratio_pos f.ratio_pos) (e.shift + f.shift)
  exact ⟨Q, g, IsProduct.exists_induces ⟨ratio, shift, bot, top⟩⟩

theorem exists_embedding (m : Embedding E F) (e : Subquotient A E) (f : Subquotient B F)
    (bot : f.sub ⊥ = m.sub (e.sub ⊥)) (top : f.sub ⊤ = m.sub (e.sub ⊤)) (ratio : f.ratio = e.ratio)
    (shift : f.shift = e.shift) : ∃ m' : Embedding A B,
    (∀ X, f.sub (m'.sub X) = m.sub (e.sub X)) ∧ ∀ Y, m'.lat (e.lat Y) = f.lat (m.lat Y) := by
  have se := e.lat_surjective
  have ne := e.ratio_pos.ne'
  choose sub hsub using fun X => f.exists_sub_eq (bot.trans_le (m.sub_le_sub.2 (e.bot_le_sub X)))
    ((m.sub_le_sub.2 (e.sub_le_top X)).trans top.ge)
  obtain ⟨sub, hsub⟩ : ∃ sub : BoundedLatticeHom A.Sub B.Sub, ∀ X, f.sub (sub X) = m.sub (e.sub X) := by
    refine ⟨⟨⟨⟨sub, fun _ _ => ?_⟩, fun _ _ => ?_⟩, ?_, ?_⟩, hsub⟩ <;> apply f.sub_injective <;>
      simp only [hsub, bot, top, map_sup, map_inf]
  obtain ⟨lat, hlat⟩ : ∃ lat : A.Lat → B.Lat, ∀ Y, lat (e.lat Y) = f.lat (m.lat Y) := by
    refine ⟨Function.extend e.lat _ default, Function.FactorsThrough.extend_apply (fun Y Z h => ?_) _⟩
    simpa only [le_antisymm_iff, e.induced.le_iff_mapsInto, f.induced.le_iff_mapsInto, MapsInto, bot, top,
      ← map_sup, ← m.lat_cut, m.lat_le_lat] using h
  obtain ⟨lat, hlat⟩ : ∃ lat : LatticeHom A.Lat B.Lat, ∀ Y, lat (e.lat Y) = f.lat (m.lat Y) := by
    refine ⟨⟨⟨lat, se.forall₂.2 fun _ _ => ?_⟩, se.forall₂.2 fun _ _ => ?_⟩, hlat⟩ <;>
      simp only [hlat, e.induced.sup_eq, e.induced.inf_eq, f.induced.sup_eq, f.induced.inf_eq, m.lat_cut, bot, top,
        map_sup, map_inf]
  have hval (X) : val (sub X) = val X := by
    simpa [hsub, bot, e.val_sub X, ratio, ne] using (f.val_sub (sub X)).symm
  have fin {X : A.Sub} (h : X.FinDeg) : (sub X).FinDeg := f.finDeg_sub.1 (hsub X ▸ m.finDeg_sub (e.finDeg_sub.2 h))
  refine ⟨⟨sub, lat, hval, se.forall.2 fun Y => ?_, by simpa using hlat E.o, fun δ => se.forall.2 fun Y => ?_,
    fun X => se.forall₂.2 fun Y Z => ?_, fin, fun h => ?_, fun {Y} _ _ _ h => ?_⟩, hsub, hlat⟩
  · simpa [hlat, bot, top, ← e.val_lat, ratio, ne] using f.val_lat (m.lat Y)
  · simpa [hlat] using hlat (δ +ᵥ Y)
  · simp only [← lat_cut, hlat, hsub, m.lat_cut]
  · simpa [hsub, bot, m.deg_sub, h, e.deg_sub h, ratio, shift, hval, ne] using (f.deg_sub (fin h)).symm
  · obtain ⟨Y, rfl⟩ := se Y
    rw [hlat, lat_slopesLE_iff, hsub, hsub, shift]
    exact m.lat_slopesLE (e.lat_slopesLE_iff.1 h)

end FontaineMazurTheory.Subquotient
