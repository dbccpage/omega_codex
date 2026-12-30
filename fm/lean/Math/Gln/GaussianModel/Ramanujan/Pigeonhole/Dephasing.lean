import Gln.GaussianModel.Ramanujan.Pigeonhole.Basic
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.NearestFlag

noncomputable section
namespace RamanujanBound
open GaussianFoundations Lin.Sub Maass.HardSubspace₂.Copies

variable {L : Lin} {ι κ : Type} {β γ : Type*}

def mask (A : Set ι) : Mat ι ι := .of (fun x => A.indicator x) fun g x k => by by_cases h : k ∈ A <;> simp [h]

@[simp] theorem mask_app (A : Set ι) (x : ι → L.M) : (mask A).app x = A.indicator x := Mat.of_app ..

def Splits (f : ι → β) (X : L.Sub ι) : Prop := ∀ B : Set β, ∀ x ∈ X, (f ⁻¹' B).indicator x ∈ X

variable {f : ι → β} {g : ι → γ} {X Y : L.Sub ι}

theorem Splits.mono (h : Splits f X) (l : ∀ i j, f i = f j → g i = g j) : Splits g X := fun B x m => by
  convert h (f '' (g ⁻¹' B)) x m using 2
  ext i; exact ⟨fun k => ⟨i, k, rfl⟩, fun ⟨j, k, e⟩ => by rwa [Set.mem_preimage, ← l j i e]⟩

variable [Finite ι] [Finite κ]

theorem splits_iff_fibres : Splits f X ↔ ∀ b, ∀ x ∈ X, {i | f i = b}.indicator x ∈ X := by
  classical
  refine ⟨fun h b => h {b}, fun h B x m => ?_⟩
  have := Fintype.ofFinite ι
  convert sum_mem (t := (Finset.univ.image f).filter (· ∈ B)) fun b _ => h b x m using 1
  ext i; simp [Set.indicator_apply]

theorem Splits.prod (h : Splits f X) (k : Splits g X) : Splits (fun i => (f i, g i)) X :=
  splits_iff_fibres.2 fun b x m => by
    convert h {b.1} _ (k {b.2} x m) using 1
    rw [Set.indicator_indicator]; congr 1; ext; simp [Prod.ext_iff]

theorem splits_const (b : β) : Splits (fun _ => b) X := splits_iff_fibres.2 fun c x m => by by_cases h : b = c <;> simp [h, m]

theorem isLat_splits (f : ι → β) : Flag.IsLat (Splits (L := L) f) where
  bot _ _ m := by simp_all
  top _ _ _ := mem_top
  inf h k B x m := ⟨h B x m.1, k B x m.2⟩
  sup h k B x m := by
    obtain ⟨a, p, b, q, rfl⟩ := mem_sup.1 m
    exact mem_sup.2 ⟨_, h B a p, _, k B b q, (Set.indicator_add' ..).symm⟩

theorem splits_iff_le : Splits f X ↔ ∀ B, X ≤ X.comap (mask (f ⁻¹' B)) := by simp [Splits, SetLike.le_def]

theorem splits_diag (f : ι → β) (X : ι → L.Sub Unit) : Splits f (diag X) := fun B x m =>
  mem_diag.2 fun i => by by_cases h : i ∈ f ⁻¹' B <;> simp [h, mem_diag.1 m i]

theorem splits_right (X : L.Sub ι) : Splits Prod.fst (X.right κ) := fun B x m =>
  mem_right.2 fun k => by by_cases h : k ∈ B <;> simp [h, mem_right.1 m k]

theorem Splits.right (h : Splits f X) : Splits (fun p => f p.2) (X.right κ) := fun B _ m =>
  mem_right.2 fun k => h B _ (mem_right.1 m k)

theorem Splits.reindex {e : ι ≃ κ} {f : κ → β} (h : Splits (fun i => f (e i)) X) : Splits f (X.reindex e) := fun B _ m =>
  mem_reindex.2 (h B _ (mem_reindex.1 m))

variable [Ranked L]

theorem isClosed_splits (f : ι → β) : IsClosed {X : L.Sub ι | Splits f X} := by
  simp only [splits_iff_le, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le continuous_id (by fun_prop)

variable [Complete L] {y z : GaussianFoundations.Flag (L.Sub ι)}

def nearestSplitFlag (f : ι → β) (y : GaussianFoundations.Flag (L.Sub ι)) : GaussianFoundations.Flag (L.Sub ι) := (exists_nearest (isLat_splits f) (isClosed_splits f) y).choose

theorem nearest_nearestSplitFlag (f : ι → β) (y : GaussianFoundations.Flag (L.Sub ι)) : Nearest (Splits f) y (nearestSplitFlag f y) :=
  (exists_nearest (isLat_splits f) (isClosed_splits f) y).choose_spec

theorem splits_nearestSplitFlag (f : ι → β) (y : GaussianFoundations.Flag (L.Sub ι)) : (nearestSplitFlag f y).In (Splits f) := (nearest_nearestSplitFlag f y).mem

theorem nearestSplitFlag_pythagoras (y : GaussianFoundations.Flag (L.Sub ι)) (h : z.In (Splits f)) :
    normalisedDist y (nearestSplitFlag f y) ^ 2 + normalisedDist (nearestSplitFlag f y) z ^ 2 ≤ normalisedDist y z ^ 2 := by
  simp only [normalisedDist_sq, ← add_div]; gcongr; exact (nearest_nearestSplitFlag f y).le h

theorem normalisedDist_nearestSplitFlag_le (y : GaussianFoundations.Flag (L.Sub ι)) (h : z.In (Splits f)) : normalisedDist y (nearestSplitFlag f y) ≤ normalisedDist y z :=
  le_of_sq_le_sq (by linarith [nearestSplitFlag_pythagoras y h, sq_nonneg (normalisedDist (nearestSplitFlag f y) z)]) (by simp)

theorem nearestSplitFlag_eq (h : z.In (Splits f)) (l : y.d2 z ≤ y.d2 (nearestSplitFlag f y)) : nearestSplitFlag f y = z :=
  Flag.d2_eq_zero.1 <| (sq_nonpos_iff _).1 <| by nlinarith [(nearest_nearestSplitFlag f y).le h, y.d2_nonneg z]

theorem nearestSplitFlag_eq_self (h : y.In (Splits f)) : nearestSplitFlag f y = y := nearestSplitFlag_eq h (by simp)

@[simp] theorem mean_nearestSplitFlag (f : ι → β) (y : GaussianFoundations.Flag (L.Sub ι)) : (nearestSplitFlag f y).mean = y.mean := (nearest_nearestSplitFlag f y).mean_eq

omit [Complete L] in
theorem Pigeon.d2_nearest_le {P} {y' z'} (h : Nearest P y y') (k : Nearest P z z') : y'.d2 z' ≤ y.d2 z := by
  have := k.le h.mem
  rw [z'.d2_comm y'] at this
  nlinarith [h.le k.mem, Flag.d2_cross_le y z y' z', y.d2_nonneg z]

theorem normalisedDist_nearestSplitFlag_nearestSplitFlag (f : ι → β) (y z : GaussianFoundations.Flag (L.Sub ι)) : normalisedDist (nearestSplitFlag f y) (nearestSplitFlag f z) ≤ normalisedDist y z :=
  normalisedDist_le_normalisedDist (Pigeon.d2_nearest_le (nearest_nearestSplitFlag ..) (nearest_nearestSplitFlag ..))

theorem nearestSplitFlag_congr (e : ∀ i j, f i = f j ↔ g i = g j) (y : GaussianFoundations.Flag (L.Sub ι)) : nearestSplitFlag f y = nearestSplitFlag g y := by
  have : Splits (L := L) f = Splits g := funext fun X => propext ⟨(·.mono fun i j => (e i j).1), (·.mono fun i j => (e i j).2)⟩
  simp only [nearestSplitFlag, this]

theorem lowers_nearestSplitFlag {m : Mat ι κ} {f' : κ → β} {z : GaussianFoundations.Flag (L.Sub κ)} {l} (h : Lowers m l y z)
    (c : ∀ B (x : ι → L.M), m.app ((f ⁻¹' B).indicator x) = (f' ⁻¹' B).indicator (m.app x)) : Lowers m l (nearestSplitFlag f y) (nearestSplitFlag f' z) :=
  (nearest_nearestSplitFlag f y).lowers (nearest_nearestSplitFlag f' z) h fun X Z p q =>
    ⟨(isLat_splits f).inf p fun B x k => by rw [mem_comap, c]; exact q B _ k,
      (isLat_splits f').sup (by rintro B _ ⟨x, k, rfl⟩; exact ⟨_, p B x k, c B x⟩) q⟩

theorem mem_nearestSplitFlag (m : Mat ι κ) {f' : κ → β} {z : GaussianFoundations.Flag (L.Sub κ)} (h : ∀ t, ∀ x ∈ y t, m.app x ∈ z t)
    (c : ∀ B (x : ι → L.M), m.app ((f ⁻¹' B).indicator x) = (f' ⁻¹' B).indicator (m.app x)) {t x} (k : x ∈ nearestSplitFlag f y t) :
    m.app x ∈ nearestSplitFlag f' z t := by
  simpa using lowers_nearestSplitFlag (l := 0) (z := z) (fun t x k => by simpa using h t x k) c t k

@[gcongr] theorem nearestSplitFlag_mono (f : ι → β) (h : y ≤ z) : nearestSplitFlag f y ≤ nearestSplitFlag f z := fun t x k => by
  simpa using mem_nearestSplitFlag (f' := f) (z := z) 1 (fun t x k => by simpa using h t k) (by simp) k

@[simp] theorem nearestSplitFlag_const (f : ι → β) (c : ℝ) : nearestSplitFlag (L := L) f (.const c) = .const c := nearestSplitFlag_eq_self ((isLat_splits f).const c)

theorem IsBdd.nearestSplitFlag (h : IsBdd y) (f : ι → β) : IsBdd (nearestSplitFlag f y) :=
  have ⟨a, b, p, q⟩ := isBdd_iff.1 h
  isBdd_iff.2 ⟨a, b, by simpa using nearestSplitFlag_mono f p, by simpa using nearestSplitFlag_mono f q⟩

theorem splits_nearestSplitFlag_of (h : y.In (Splits g)) (f : ι → β) : (nearestSplitFlag f y).In (Splits g) := fun t B x k => by
  simpa using mem_nearestSplitFlag (f' := f) (z := y) (mask (g ⁻¹' B)) (fun t x k => by simpa using h t B x k)
    (by simp [Set.indicator_indicator, Set.inter_comm]) k

theorem nearestSplitFlag_after (f : ι → β) (g : ι → γ) (y : GaussianFoundations.Flag (L.Sub ι)) :
    normalisedDist (nearestSplitFlag f y) (nearestSplitFlag g (nearestSplitFlag f y)) ≤ normalisedDist y (nearestSplitFlag g y) :=
  (normalisedDist_nearestSplitFlag_le _ (splits_nearestSplitFlag_of (splits_nearestSplitFlag g y) f)).trans (normalisedDist_nearestSplitFlag_nearestSplitFlag ..)

theorem nearestSplitFlag_map {f' : κ → γ} {m : Flag.Map (L.Sub ι) (L.Sub κ)} (e : m.IsEmb) (m' : Flag.Map (L.Sub κ) (L.Sub ι))
    (i : ∀ X, m (m' X) = X) (h : ∀ X, Splits f X → Splits f' (m X)) (k : ∀ X, Splits f' X → Splits f (m' X)) (y : GaussianFoundations.Flag (L.Sub ι)) :
    nearestSplitFlag f' (y.map m) = (nearestSplitFlag f y).map m := by
  refine nearestSplitFlag_eq (fun t => h _ (splits_nearestSplitFlag f y t)) ?_
  rw [show nearestSplitFlag f' (y.map m) = ((nearestSplitFlag f' (y.map m)).map m').map m by ext1; simp [i], e.d2, e.d2]
  refine le_of_sq_le_sq (le_of_add_le_of_nonneg_left ((nearest_nearestSplitFlag f y).le fun t => ?_) (sq_nonneg _)) (by simp)
  exact k _ (splits_nearestSplitFlag _ _ t)

theorem nearestSplitFlag_move (e : ι ≃ κ) (f : κ → β) (y : GaussianFoundations.Flag (L.Sub ι)) : nearestSplitFlag f (move e y) = move e (nearestSplitFlag (fun i => f (e i)) y) :=
  nearestSplitFlag_map (isEmb_moveMap e) (moveMap e.symm) (fun X => by ext; simp) (fun _ => .reindex) (fun _ h => .reindex (by simpa)) y

theorem nearestSplitFlag_rep (f : ι → β) (y : GaussianFoundations.Flag (L.Sub ι)) : nearestSplitFlag (fun p => f p.2) (rep κ y) = rep κ (nearestSplitFlag f y) := by
  cases isEmpty_or_nonempty κ
  · ext t x; rw [Subsingleton.elim x 0]; simp
  refine Flag.eq_of_le_of_mean_le (fun t x m => mem_right.2 fun k => ?_) (by simp [mean_rep])
  simpa using mem_nearestSplitFlag (f' := f) (z := y) (.pull (k, ·)) (fun t x m => by simpa using mem_right.1 m k) (fun _ _ => by simp; rfl) m

theorem nearestSplitFlag_mem {P : Class L} (c : P.Closed) (h : ∀ t, P (y t)) (f : ι → β) (t) : P (nearestSplitFlag f y t) := by
  obtain ⟨z, n⟩ := exists_nearest (Flag.isLat_class P) (c ι) (nearestSplitFlag f y)
  have s : z.In (Splits f) := fun t => splits_iff_le.2 fun B => by
    simpa using n.lowers (f := mask (f ⁻¹' B)) (l := 0) n (fun t => by simpa using splits_iff_le.1 (splits_nearestSplitFlag f y t) B)
      (fun X Z p q => ⟨P.inf p (P.comap q), P.sup (P.map p) q⟩) t
  rw [nearestSplitFlag_eq s]; exact n.mem t
  rw [y.d2_comm, y.d2_comm]
  exact le_of_sq_le_sq (le_of_add_le_of_nonneg_right (n.le h) (sq_nonneg _)) (by simp)

def phase (f : ι → β) (y : GaussianFoundations.Flag (L.Sub ι)) : ℝ := normalisedDist y (nearestSplitFlag f y)

@[simp] theorem phase_nonneg : 0 ≤ phase f y := normalisedDist_nonneg ..
theorem phase_le (h : z.In (Splits f)) : phase f y ≤ normalisedDist y z := normalisedDist_nearestSplitFlag_le y h

theorem phase_mono (l : ∀ i j, f i = f j → g i = g j) (y : GaussianFoundations.Flag (L.Sub ι)) : phase g y ≤ phase f y :=
  phase_le fun t => (splits_nearestSplitFlag f y t).mono l

theorem phase_prod_le (f : ι → β) (g : ι → γ) (y : GaussianFoundations.Flag (L.Sub ι)) : phase (fun i => (f i, g i)) y ≤ phase f y + phase g y :=
  (phase_le fun t => (splits_nearestSplitFlag_of (splits_nearestSplitFlag f y) g t).prod (splits_nearestSplitFlag g _ t)).trans <|
    (normalisedDist_triangle _ (nearestSplitFlag f y) _).trans (add_le_add le_rfl (nearestSplitFlag_after f g y))

theorem phase_eq_zero (h : y.In (Splits f)) : phase f y = 0 := by rw [phase, nearestSplitFlag_eq_self h, normalisedDist_self]

theorem phase_move (e : ι ≃ κ) (f : κ → β) (y : GaussianFoundations.Flag (L.Sub ι)) : phase f (move e y) = phase (fun i => f (e i)) y := by
  rw [phase, nearestSplitFlag_move, normalisedDist_move, phase]

theorem phase_rep [Nonempty κ] (f : ι → β) (y : GaussianFoundations.Flag (L.Sub ι)) : phase (fun p => f p.2) (rep κ y) = phase f y := by
  rw [phase, nearestSplitFlag_rep, normalisedDist_rep, phase]

end RamanujanBound
