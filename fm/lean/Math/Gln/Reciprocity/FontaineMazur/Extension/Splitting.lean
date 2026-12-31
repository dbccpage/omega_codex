import Gln.Reciprocity.FontaineMazur.Extension.Substructure
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Subquotient
import Gln.Reciprocity.FontaineMazur.Ground.Limit.DegreesAndSlopes

noncomputable section

open Set MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {A E F : Bundle Λ}

@[ext] structure Splitting (E : Bundle Λ) where
  fst : E.Sub
  snd : E.Sub
  isCompl : IsCompl fst snd
  finDeg_fst : fst.FinDeg
  finDeg_snd : snd.FinDeg
  le_deg : (⊤ : E.Sub).deg ≤ fst.deg + snd.deg

namespace Splitting

macro_rules | `(tactic| fin_deg) => `(tactic| with_reducible first | exact finDeg_fst _ | exact finDeg_snd _)

variable (s : Splitting E) {S T : E.Sub} {Y Z : E.Lat}

@[simps] def ofDegGE [E.IsNeutral] (h : IsCompl S T) (hS : S.DegGE 0) (hT : T.DegGE 0) : Splitting E :=
  ⟨S, T, h, hS.1, hT.1, by simpa using add_nonneg hS.2 hT.2⟩

@[simps] def symm : Splitting E :=
  ⟨s.snd, s.fst, s.isCompl.symm, s.finDeg_snd, s.finDeg_fst, s.le_deg.trans (add_comm ..).le⟩

def Splits (S : E.Sub) : Prop := S ≤ S ⊓ s.fst ⊔ S ⊓ s.snd

def SplitsLat (Y : E.Lat) : Prop := val Y ≤ Y.vol s.fst + Y.vol s.snd

theorem val_add : val s.fst + val s.snd = E.dim := by
  simp [← val_sup_add_val_inf s.fst, s.isCompl.sup_eq_top, s.isCompl.inf_eq_bot]

theorem lat_deg_add_le (Y : E.Lat) : Y.deg s.fst + Y.deg s.snd ≤ Y.deg ⊤ := by
  simpa [s.isCompl.sup_eq_top, s.isCompl.inf_eq_bot] using Y.deg_supermodular s.finDeg_fst s.finDeg_snd

theorem deg_add : s.fst.deg + s.snd.deg = (⊤ : E.Sub).deg :=
  le_antisymm (by simpa using s.lat_deg_add_le E.o) s.le_deg

theorem degGE_fst_of_le {c : ℝ} (h : ∀ X : E.Sub, X.FinDeg → X.deg ≤ c) : s.fst.DegGE ((⊤ : E.Sub).deg - c) :=
  ⟨s.finDeg_fst, by linarith [s.le_deg, h _ s.finDeg_snd]⟩

theorem degGE_fst [E.IsNeutral] : s.fst.DegGE 0 := by simpa using s.degGE_fst_of_le fun _ => IsNeutral.deg_nonpos

theorem vol_add_le (Y : E.Lat) : Y.vol s.fst + Y.vol s.snd ≤ val Y := by
  have := s.lat_deg_add_le Y
  simp only [Lat.deg, Lat.vol_top] at this
  linarith [s.le_deg]

theorem splitsLat_iff : s.SplitsLat Y ↔ Y.deg ⊤ ≤ Y.deg s.fst + Y.deg s.snd := by
  simp only [SplitsLat, Lat.deg, Lat.vol_top, ← s.deg_add]
  constructor <;> intro <;> linarith

theorem inf_parts (S T : E.Sub) : S ⊓ s.fst ⊓ (T ⊓ s.snd) = ⊥ :=
  (s.isCompl.disjoint.mono inf_le_right inf_le_right).eq_bot

theorem val_parts (S T : E.Sub) : val (S ⊓ s.fst ⊔ T ⊓ s.snd) = val (S ⊓ s.fst) + val (T ⊓ s.snd) := by
  rw [← val_sup_add_val_inf, s.inf_parts, E.val_bot, add_zero]

theorem val_add_le (S : E.Sub) : val (S ⊓ s.fst) + val (S ⊓ s.snd) ≤ val S :=
  s.val_parts S S ▸ val_mono (sup_le inf_le_left inf_le_left)

theorem splits_iff_val : s.Splits S ↔ val S ≤ val (S ⊓ s.fst) + val (S ⊓ s.snd) := by
  rw [← s.val_parts]
  exact ⟨fun h => val_mono h, fun h => (eq_of_le_of_val_le (sup_le inf_le_left inf_le_left) h).ge⟩

theorem splits_bot : s.Splits ⊥ := bot_le

theorem splits_top : s.Splits ⊤ := by simp [Splits, s.isCompl.sup_eq_top]

theorem splitsLat_o : s.SplitsLat E.o := by simp [SplitsLat]

theorem isClosed_splits : IsClosed {S | s.Splits S} :=
  isClosed_le continuous_id ((continuous_id.inf continuous_const).sup (continuous_id.inf continuous_const))

def gr (S : E.Sub) : E.Sub := S ⊓ s.fst ⊔ (S ⊔ s.fst) ⊓ s.snd

theorem sup_fst_sup_snd (S : E.Sub) : S ⊔ s.fst ⊔ s.snd = ⊤ := by simp [sup_assoc, s.isCompl.sup_eq_top]

theorem val_gr (S : E.Sub) : val (s.gr S) = val S := by
  have := val_sup_add_val_inf (S ⊔ s.fst) s.snd
  rw [sup_fst_sup_snd, E.val_top] at this
  rw [gr, val_parts]
  linarith [s.val_add, val_sup_add_val_inf S s.fst]

theorem gr_mono (h : S ≤ T) : s.gr S ≤ s.gr T := by unfold gr; gcongr

theorem finDeg_gr (h : S.FinDeg) : (s.gr S).FinDeg := by unfold gr; fin_deg

theorem splits_gr (S : E.Sub) : s.Splits (s.gr S) :=
  sup_le_sup (le_inf le_sup_left inf_le_right) (le_inf le_sup_right inf_le_right)

theorem deg_parts_le (Y : E.Lat) (hS : S.FinDeg) (hT : T.FinDeg) :
    Y.deg (S ⊓ s.fst) + Y.deg (T ⊓ s.snd) ≤ Y.deg (S ⊓ s.fst ⊔ T ⊓ s.snd) := by
  simpa only [s.inf_parts, Lat.deg_bot, add_zero] using Y.deg_supermodular (hS.inf s.finDeg_fst) (hT.inf s.finDeg_snd)

variable {s}

namespace Splits

theorem symm (h : s.Splits S) : s.symm.Splits S := h.trans (sup_comm ..).le

theorem eq (h : s.Splits S) : S ⊓ s.fst ⊔ S ⊓ s.snd = S := le_antisymm (sup_le inf_le_left inf_le_left) h

theorem val_add (h : s.Splits S) : val (S ⊓ s.fst) + val (S ⊓ s.snd) = val S := by rw [← s.val_parts, h.eq]

theorem sup_inf_aux (h : s.Splits S) (k : s.Splits T) :
    s.Splits (S ⊔ T) ∧ s.Splits (S ⊓ T) ∧ Distributes s.fst S T := by
  have a := val_inf_supermodular s.fst S T
  have b := val_inf_supermodular s.snd S T
  simp only [splits_iff_val, distributes_iff_val, inf_comm s.fst, inf_comm s.snd] at *
  refine ⟨?_, ?_, ?_⟩ <;> linarith [s.val_add_le (S ⊔ T), s.val_add_le (S ⊓ T), val_sup_add_val_inf S T]

theorem sup (h : s.Splits S) (k : s.Splits T) : s.Splits (S ⊔ T) := (h.sup_inf_aux k).1

theorem inf (h : s.Splits S) (k : s.Splits T) : s.Splits (S ⊓ T) := (h.sup_inf_aux k).2.1

theorem sup_inf_fst (h : s.Splits S) (k : s.Splits T) : (S ⊔ T) ⊓ s.fst = S ⊓ s.fst ⊔ T ⊓ s.fst := by
  simpa only [inf_comm s.fst] using (h.sup_inf_aux k).2.2.inf_sup

theorem val_modular (h : s.Splits S) (k : s.Splits T) :
    val ((S ⊔ T) ⊓ s.fst) + val (S ⊓ T ⊓ s.fst) = val (S ⊓ s.fst) + val (T ⊓ s.fst) := by
  rw [h.sup_inf_fst k, inf_inf_distrib_right, val_sup_add_val_inf]

theorem sup_fst_inf_snd (h : s.Splits S) : (S ⊔ s.fst) ⊓ s.snd = S ⊓ s.snd := by
  have k : s.Splits s.fst := by simp [Splits]
  simpa [s.isCompl.inf_eq_bot] using h.symm.sup_inf_fst k.symm

theorem gr_eq (h : s.Splits S) : s.gr S = S := by rw [gr, h.sup_fst_inf_snd, h.eq]

end Splits

namespace SplitsLat

variable (y : s.SplitsLat Y)
include y

theorem symm : s.symm.SplitsLat Y := le_trans y (add_comm ..).le

theorem sup_inf_aux (z : s.SplitsLat Z) : s.SplitsLat (Y ⊔ Z) ∧ s.SplitsLat (Y ⊓ Z) := by
  unfold SplitsLat at *
  constructor <;> linarith [Y.vol_add_vol_le Z s.fst, Y.vol_add_vol_le Z s.snd, s.vol_add_le (Y ⊔ Z),
    s.vol_add_le (Y ⊓ Z), val_sup_add_val_inf Y Z]

theorem deg_le (fin : S.FinDeg) : Y.deg S ≤ Y.deg (S ⊓ s.fst) + Y.deg ((S ⊔ s.fst) ⊓ s.snd) := by
  have := Y.deg_supermodular (fin.sup s.finDeg_fst) s.finDeg_snd
  rw [sup_fst_sup_snd] at this
  linarith [s.splitsLat_iff.1 y, Y.deg_supermodular fin s.finDeg_fst]

theorem deg_add (h : s.Splits S) (fin : S.FinDeg) : Y.deg (S ⊓ s.fst) + Y.deg (S ⊓ s.snd) = Y.deg S :=
  le_antisymm (by simpa only [h.eq] using s.deg_parts_le Y fin fin) (h.sup_fst_inf_snd ▸ y.deg_le fin)

theorem vol_add (h : s.Splits S) : Y.vol (S ⊓ s.fst) + Y.vol (S ⊓ s.snd) = Y.vol S := by
  have cont : Continuous s.gr :=
    (continuous_id.inf continuous_const).sup ((continuous_id.sup continuous_const).inf continuous_const)
  rw [← h.gr_eq]
  refine E.dense_finDeg.induction
    (P := fun S => Y.vol (s.gr S ⊓ s.fst) + Y.vol (s.gr S ⊓ s.snd) = Y.vol (s.gr S)) (fun T fin => ?_)
    (isClosed_eq ((continuous_const.latVol (cont.inf continuous_const)).add
      (continuous_const.latVol (cont.inf continuous_const))) (continuous_const.latVol cont)) S
  have a := y.deg_add (s.splits_gr T) (s.finDeg_gr fin)
  have b := s.splitsLat_o.deg_add (s.splits_gr T) (s.finDeg_gr fin)
  simp only [Lat.deg, Lat.o_vol] at a b
  linarith

theorem cut_aux (z : s.SplitsLat Z) (h : s.Splits S) :
    s.SplitsLat (S.cut Y Z) ∧ (S.cut Y Z).vol s.fst = ((S ⊓ s.fst).cut Y Z).vol s.fst := by
  have le (D : E.Sub) := Lat.vol_mono (Sub.cut_mono_left (inf_le_left : S ⊓ D ≤ S) Y Z) D
  have eq (D : E.Sub) := Sub.cut_vol_of_ge (inf_le_right : S ⊓ D ≤ D) Y Z
  have a := y.vol_add h
  have b := (y.sup_inf_aux z).2.vol_add h
  unfold SplitsLat at *
  constructor <;> linarith [le s.fst, le s.snd, eq s.fst, eq s.snd, S.val_cut Y Z, s.vol_add_le (S.cut Y Z)]

theorem deg_modular (h : s.Splits S) (k : s.Splits T) (hS : S.FinDeg) (hT : T.FinDeg)
    (eq : Y.deg (S ⊔ T) + Y.deg (S ⊓ T) = Y.deg S + Y.deg T) :
    Y.deg ((S ⊔ T) ⊓ s.fst) + Y.deg (S ⊓ T ⊓ s.fst) = Y.deg (S ⊓ s.fst) + Y.deg (T ⊓ s.fst) := by
  have a := Y.deg_supermodular (hS.inf s.finDeg_fst) (hT.inf s.finDeg_fst)
  have b := Y.deg_supermodular (hS.inf s.symm.finDeg_fst) (hT.inf s.symm.finDeg_fst)
  rw [← h.sup_inf_fst k, ← inf_inf_distrib_right] at a
  rw [← h.symm.sup_inf_fst k.symm, ← inf_inf_distrib_right, symm_fst] at b
  linarith [y.deg_add h hS, y.deg_add k hT, y.deg_add (h.sup k) (hS.sup hT), y.deg_add (h.inf k) (hS.inf hT)]

theorem splits_harderNarasimhanStep (k : s.Splits T) (h : s.Splits S) (le : FinLE T S) (t : ℝ) :
    s.Splits (harderNarasimhanStep Y.deg T S t) := by
  have best := slopeExcess_eq_harderNarasimhanStep Y.deg le t
  set X := harderNarasimhanStep Y.deg T S t
  have fin : X.FinDeg := finDeg_harderNarasimhanStep
  have top : s.gr X ≤ S := (s.gr_mono harderNarasimhanStep_le).trans h.gr_eq.le
  have deg : Y.deg X ≤ Y.deg (s.gr X) := (y.deg_le fin).trans (s.deg_parts_le Y fin (by fin_deg))
  have : SlopesGE Y.deg T (s.gr X) t :=
    ⟨k.gr_eq.ge.trans (s.gr_mono (le_harderNarasimhanStep le)), le.2, s.finDeg_gr fin, fun hU h₁ h₂ => by
      rw [val_gr]; linarith [le_slopeExcess Y.deg t hU h₁ (h₂.trans top)]⟩
  have eq : s.gr X = X := eq_of_le_of_val_le (this.le_harderNarasimhanStep top) (s.val_gr X).ge
  exact eq ▸ s.splits_gr X

end SplitsLat

variable (s)

@[simps] def substructure : Substructure E where
  subs := {S | s.Splits S}
  lats := {Y | s.SplitsLat Y}
  bot_mem := s.splits_bot
  top_mem := s.splits_top
  sup_mem := Splits.sup
  inf_mem := Splits.inf
  isClosed := s.isClosed_splits
  o_mem := s.splitsLat_o
  latClosed :=
    { sup y z := (SplitsLat.sup_inf_aux y z).1
      inf y z := (SplitsLat.sup_inf_aux y z).2
      vadd δ Y y := show s.SplitsLat _ by
        have y : val Y ≤ _ := y
        simp only [SplitsLat, Lat.val_vadd, Lat.vadd_vol, ← s.val_add]; linarith
      cut h y z := (SplitsLat.cut_aux y z h).1
      isClosed := isClosed_le (by fun_prop) (by fun_prop) }
  lattice_harderNarasimhanStep_mem := SplitsLat.splits_harderNarasimhanStep

@[simps] def map (e : Embedding E F) : Splitting F :=
  ⟨e.sub s.fst, e.sub s.snd, s.isCompl.map e.sub, e.finDeg_sub s.finDeg_fst, e.finDeg_sub s.finDeg_snd, by
    rw [e.deg_sub s.finDeg_fst, e.deg_sub s.finDeg_snd, s.deg_add, ← e.deg_sub .top, map_top]⟩

@[simp] theorem splits_map (e : Embedding E F) : (s.map e).Splits (e.sub S) ↔ s.Splits S := by
  simp only [Splits, map_fst, map_snd, ← map_inf, ← map_sup, e.sub_le_sub]

@[simp] theorem splitsLat_map (e : Embedding E F) : (s.map e).SplitsLat (e.lat Y) ↔ s.SplitsLat Y := by
  simp [SplitsLat]

theorem splits_left (t : Tensor A F E) (r : Splitting F) (h : s.fst = t.right r.fst) (k : s.snd = t.right r.snd)
    (S : A.Sub) : s.Splits (t.left S) := by
  simp [splits_iff_val, h, k, ← mul_add, r.val_add]

theorem splitsLat_left (t : Tensor A F E) (r : Splitting F) (h : s.fst = t.right r.fst) (k : s.snd = t.right r.snd)
    (Y : A.Lat) : s.SplitsLat (t.lat Y F.o) := by
  have f {T : F.Sub} := t.lat_deg_inf Y F.o (T := T) .top
  simp only [map_top, top_inf_eq, Lat.o_deg] at f
  rw [splitsLat_iff, h, k, ← map_top t.right, f .top, f r.finDeg_fst, f r.finDeg_snd, F.val_top, ← r.val_add,
    ← r.deg_add]
  linarith

section Induced

variable (e : Subquotient A E)

theorem ratio_mul_val_inf_res (X : A.Sub) (D : E.Sub) :
    e.ratio * val (X ⊓ e.res D) = val (e.sub X ⊓ D) - val (e.sub ⊥ ⊓ D) := by
  have ge : e.sub ⊥ ≤ e.sub X := e.sub_le_sub.2 bot_le
  have a := e.val_sub (X ⊓ e.res D)
  rw [map_inf, e.sub_res, ← inf_sup_assoc_of_le _ ge, inf_comm D, ← inf_assoc,
    inf_eq_left.2 (e.sub_le_sub.2 le_top)] at a
  have b := val_sup_add_val_inf (e.sub X ⊓ D) (e.sub ⊥)
  rw [inf_right_comm, inf_eq_right.2 ge] at b
  linarith

variable (bot : s.Splits (e.sub ⊥)) (top : s.Splits (e.sub ⊤))
include bot

theorem val_inf_res_add {X : A.Sub} (h : s.Splits (e.sub X)) :
    val (X ⊓ e.res s.fst) + val (X ⊓ e.res s.snd) = val X := by
  refine mul_left_cancel₀ e.ratio_pos.ne' ?_
  rw [mul_add, ratio_mul_val_inf_res, ratio_mul_val_inf_res]
  linarith [h.val_add, bot.val_add, e.val_sub X]

include top

theorem isCompl_res : IsCompl (e.res s.fst) (e.res s.snd) := by
  have sup : e.res s.fst ⊔ e.res s.snd = ⊤ := top_unique <| e.sub_le_sub.1 <| by
    rw [map_sup, e.sub_res, e.sub_res, inf_comm s.fst, inf_comm s.snd]
    exact le_trans top (sup_le_sup le_sup_left le_sup_left)
  have a := s.val_inf_res_add e bot top
  rw [top_inf_eq, top_inf_eq, ← val_sup_add_val_inf, sup] at a
  exact .of_eq (CompleteMetricLattice.eq_bot_of_val_nonpos (by linarith)) sup

theorem le_deg_res (y : s.SplitsLat Y) :
    (e.lat Y).deg ⊤ ≤ (e.lat Y).deg (e.res s.fst) + (e.lat Y).deg (e.res s.snd) := by
  have fb := e.finDeg_sub.2 .bot
  have ft := e.finDeg_sub.2 .top
  have key {D : E.Sub} (fin : D.FinDeg) : Y.deg (e.sub ⊤ ⊓ D) - Y.deg (e.sub ⊥ ⊓ D) ≤
      e.ratio * ((e.lat Y).deg (e.res D) + e.shift * val (e.res D)) := by
    have a := Y.deg_supermodular (ft.inf fin) fb
    have b := e.lat_deg_sub Y (e.finDeg_res fin)
    rw [inf_right_comm, inf_eq_right.2 (e.sub_le_sub.2 bot_le)] at a
    rw [e.sub_res, inf_comm] at b
    linarith
  have c := e.lat_deg_sub Y .top
  rw [← s.val_inf_res_add e bot top, top_inf_eq, top_inf_eq] at c
  refine le_of_mul_le_mul_left ?_ e.ratio_pos
  linarith [key s.finDeg_fst, key s.finDeg_snd, y.deg_add bot fb, y.deg_add top ft]

@[simps] def induced : Splitting A :=
  ⟨_, _, s.isCompl_res e bot top, e.finDeg_res s.finDeg_fst, e.finDeg_res s.finDeg_snd, by
    simpa using s.le_deg_res e bot top s.splitsLat_o⟩

theorem induced_splits {X : A.Sub} (h : s.Splits (e.sub X)) : (s.induced e bot top).Splits X :=
  (splits_iff_val _).2 (s.val_inf_res_add e bot h).ge

theorem induced_splits_res (h : s.Splits S) : (s.induced e bot top).Splits (e.res S) :=
  s.induced_splits e bot top (e.sub_res S ▸ (h.inf top).sup bot)

theorem induced_splitsLat (y : s.SplitsLat Y) : (s.induced e bot top).SplitsLat (e.lat Y) :=
  (splitsLat_iff _).2 (s.le_deg_res e bot top y)

theorem res_inf_fst (h : s.Splits S) : e.res (S ⊓ s.fst) = e.res S ⊓ e.res s.fst := by
  refine le_antisymm (e.res_mono.map_inf_le ..) (e.sub_le_sub.1 ?_)
  rw [map_inf, e.sub_res, e.sub_res, e.sub_res, ← inf_sup_assoc_of_le _ le_sup_right, ← inf_assoc,
    (h.inf top).sup_inf_fst bot, inf_right_comm S]
  exact sup_le (inf_le_left.trans (sup_le_sup_left inf_le_left _)) le_sup_right

end Induced

end Splitting

theorem Scales.BundleLimit.exists_splitting {ι : Type} {c : Scales ι} {Λs : ι → DepthSpace}
    {D : c.DepthLimit Λs Λ} {P : ∀ i, Bundle (Λs i)} [tame : c.IsTame P] (L : c.BundleLimit D P E)
    (s : ∀ i, Splitting (P i)) : ∃ s' : Splitting E,
      L.SubLim (fun i => (s i).fst) s'.fst ∧ L.SubLim (fun i => (s i).snd) s'.snd ∧
      (∀ {S S'}, L.SubLim S S' → (∀ i, (s i).Splits (S i)) → s'.Splits S') ∧
      ∀ {Y Y'}, L.LatLim Y Y' → (∀ i, (s i).SplitsLat (Y i)) → s'.SplitsLat Y' := by
  have ex (s : ∀ i, Splitting (P i)) : ∃ S, L.SubLim (fun i => (s i).fst) S ∧ S.FinDeg := by
    obtain ⟨C, hC⟩ := tame.dim_le
    obtain ⟨t, ht⟩ := tame.deg_le 1 one_pos
    refine (L.exists_of_degGE (a := -(|t| * C + 1)) ?_).imp fun _ h => ⟨h.1, h.2.1⟩
    filter_upwards [hC, ht] with i hC ht
    have a := (ht _ (s i).finDeg_snd).2
    rw [← (s i).val_add, add_sub_cancel_right] at a
    have b : t * val (s i).fst ≤ |t| * C := mul_le_mul (le_abs_self t) ((val_mono le_top).trans hC)
      (CompleteMetricLattice.val_nonneg _) (abs_nonneg t)
    exact ⟨(s i).finDeg_fst, by nlinarith [(s i).le_deg, c.factor_pos i]⟩
  obtain ⟨S, hS, fS⟩ := ex s
  obtain ⟨T, hT : L.SubLim (fun i => (s i).snd) T, fT⟩ := ex fun i => (s i).symm
  refine ⟨⟨S, T, .of_eq ((hS.inf hT).eq .bot (.of_forall fun i => (s i).isCompl.inf_eq_bot))
    ((hS.sup hT).eq .top (.of_forall fun i => (s i).isCompl.sup_eq_top)), fS, fT, ?_⟩, hS, hT,
    fun l h => l.le ((l.inf hS).sup (l.inf hT)) (.of_forall h), fun l h => ?_⟩
  · refine le_of_forall_pos_le_add fun ε pos => Scales.le_of_tendsto_div (best_top L).tendsto_deg ?_
    filter_upwards [hS.eventually_deg_le (a := S.deg + ε / 2) fun _ => by linarith,
      hT.eventually_deg_le (a := T.deg + ε / 2) fun _ => by linarith] with i a b
    linarith [a (s i).finDeg_fst, b (s i).finDeg_snd, (s i).le_deg]
  · exact le_of_tendsto_of_tendsto' l.tendsto_val ((hS.tendsto_vol l).add (hT.tendsto_vol l)) fun i => by
      rw [← add_div]; exact div_le_div_of_nonneg_right (h i) (c.factor_pos i).le

end FontaineMazurTheory
