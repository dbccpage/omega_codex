import Gln.GaussianModel.SteinbergForms.Canonical.Forms.ChartHypotheses
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.CommonConstants
import Gln.GaussianModel.SteinbergForms.Canonical.RationalFunctions
import Gln.GaussianModel.SteinbergForms.Crossing.Averaging.FarNumber

noncomputable section
namespace SteinbergForms.Canonical.ChartLimitComparison
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling
open SteinbergRankThree (Bop)
open Lin.Map (mem_preimage mem_image)

section
variable {K : Lin} [Tensor K] [ValuedField K] {θ : ℝ} {A X : K.Sub Unit}

abbrev slant (A X : K.Sub Unit) : K.Sub (Unit ⊕ Unit) := A.map .inl ⊔ X.map (.inl - .inr)

theorem len_slant : len (ball 0) ((Lin.Map.ofMat .inr).act (ball 0) ⊔ ball 1 ⊔ sub (slant A X)) ≤ len (ball 0) (lat X ⊔ ball 1 ⊔ sub A) := by
  set Z := (Lin.Map.ofMat .inr).act (ball 0) ⊔ ball 1 ⊔ sub (slant A X) with e
  have l : (ball 0).map .inr ≤ Z ∧ ball 1 ≤ Z ∧ (sub A).map .inl ≤ Z ∧ (sub X).map (.inl - .inr) ≤ Z := by simpa [and_assoc] using e.ge
  clear_value Z; clear e
  have w : (ball 0 : K.Mod (Unit ⊕ Unit)) ≲ Z := ⟨1, by simpa using l.2.1⟩
  have inl (t) := map_ball_le (K := K) (.inl : Mat Unit (Unit ⊕ Unit)) t
  calc _ ≤ len ((ball 0).map .inl ⊔ Z) Z := len_mono_left (by grw [← l.1, ← ball_prod, prod_eq_sup]) _ ((w.mono (inl 0) le_rfl).sup .rfl)
    _ ≤ len ((ball 0).map .inl) ((lat X ⊔ ball 1 ⊔ sub A).map (.inl : Mat Unit (Unit ⊕ Unit))) := by
      rw [len_sup]
      refine len_mono_right _ ?_ (Within.map (Y := ball 0) (Z := lat X ⊔ ball 1 ⊔ sub A) (by within) _)
      simp only [Lin.Sub.map_sup, sup_le_iff]
      refine ⟨⟨?_, (inl 1).trans l.2.1⟩, l.2.2.1⟩
      rintro _ ⟨x, h, rfl⟩
      simpa using add_mem (l.2.2.2 ⟨x, h.1, rfl⟩) (l.1 ⟨x, h.2, rfl⟩)
    _ ≤ _ := len_map_le ..

theorem excess_slant (G : K.Map (Unit ⊕ Unit) Unit) : letI d := dist G.graph (along (.ofMat .inr) (slant A X)); letI g := G.comp (.ofMat .inl)
    exc A g.ker ≤ d ∧ exc X (g - 1).ker ≤ d := by
  simp only [← Lin.Map.rk_image]
  constructor <;> refine (rk_mono (Lin.Map.image_le_iff.2 fun x h => mem_preimage.2 ?_)).trans (rk_le_dist_along ..)
  · exact SetLike.le_def.1 le_sup_right (mem_image.2 ⟨Mat.inl.app x, SetLike.le_def.1 le_sup_left ⟨x, h, rfl⟩, rfl⟩)
  · refine Lin.Sub.mem_sup.2 ⟨_, mem_image.2 ⟨x, trivial, rfl⟩, _, mem_image.2 ⟨(Mat.inl - Mat.inr).app x, SetLike.le_def.1 le_sup_right ⟨x, h, rfl⟩, rfl⟩, by simp⟩

theorem len_le_rk {a b : Type} [Finite a] [Finite b] (f : K.Map a b) (p : 0 ≤ θ) : len (f.act (ball 0) ⊓ ball (-1)) (ball θ) ≤ (θ + 1) * rk f.range := by
  simpa [abs_of_nonneg (add_nonneg p zero_le_one)] using FilledFibreForms.len_inf_ball_le (f.act (ball 0)) (-1) θ

theorem len_pair (f u b : Bop K) (A : K.Sub Unit) (p : 0 ≤ θ) : len ((Bop.toMap !![f * u; b]).act (ball 0) ⊓ ball (-1)) (ball θ) ≤
    (θ + 1) * (1 - rk A + exc A (Bop.val f).ker + dist ((Bop.val u).preimage A) (Bop.val b).ker) := by
  grw [len_le_rk _ p]; gcongr
  let π : K.Map (Fin 1) Unit := .ofMat (.pull 0)
  have : π.preimage ((Bop.val u).preimage (Bop.val f).ker ⊓ (Bop.val b).ker) ≤ (Bop.toMap !![f * u; b]).ker := fun x h => by
    simp [funext_iff, π] at h ⊢; simpa [Bop.toMap, Unique.forall_iff] using h
  have top {a : Type} [Finite a] (π : K.Map a Unit) (X) : exc ⊤ (π.preimage X) ≤ exc ⊤ X := by simpa using π.excess_preimage_le₄ ⊤ X
  rw [Lin.Map.rk_image]
  grw [← excess_le_dist₂, ← (Bop.val u).excess_preimage_le₄ A, add_assoc, ← excess_inf_le₂, excess_mono₃ le_rfl this, top, excess_triangle₄ ⊤ ((Bop.val u).preimage A), top]
  simp [exc]

theorem le_lenIn {c c' g u : Bop K} (inv : c' * c = 1) (d : c'.lattice ≤ ball (-1)) (i : (c * g).lattice ≤ ball 0) (j : u.lattice ≤ ball 0) (one : 1 ≤ θ) :
    (θ - 1) * rk (Bop.val g - 1).ker - (θ - lenIn (-1) θ u) ≤ lenIn (-1) θ (c * g * u) := by
  have deep {a : Bop K} {s} (h : a.lattice ≤ ball s) : (Bop.val a).act (ball θ) ≤ ball (θ + s) := by simpa [Bop.lattice, ← act_twist] using (twist θ).mono h
  have neg : (ball 0 : K.Mod Unit) ≤ ball (-1) := ball_le_ball (by simp)
  rw [FilledFibreForms.lenIn_eq (j.trans neg), FilledFibreForms.lenIn_eq ((Bop.lattice_mul ..).trans_le (((act_mono _ j).trans i).trans neg)), Bop.lattice_mul]
  have a : len (lat (Bop.val g - 1).ker) (ball (θ + -1)) ≤ len (c * g).lattice (ball θ) := by
    have w : (c * g).lattice ≲ ball θ := i.trans_within (by within)
    refine (len_mono ?_ (deep d) (w.act _)).trans (len_act_le (Bop.val c') _ _ w)
    rw [← Bop.lattice_mul, ← mul_assoc, inv, one_mul]
    generalize e : (Bop.val g - 1).ker = X
    have z : (Bop.val g - 1).act (lat X) ≤ ⊥ := Lin.Map.image_le_iff.2 (inf_le_left.trans (by simp [← e]))
    have := (act_sub_le (Bop.val g) (Bop.val g - 1) (lat X)).trans (sup_le (act_mono _ inf_le_right) (z.trans bot_le))
    rwa [sub_sub_cancel, act_one] at this
  have b := len_triangle (c * g).lattice ((Bop.val (c * g)).act (u.lattice ⊔ ball θ)) (ball θ) ((by within : (ball 0 : K.Mod Unit) ≲ u.lattice ⊔ ball θ).act _)
    (((act_mono _ (sup_le j (ball_le_ball (by linarith)))).trans i).trans_within (by within))
  grw [Bop.lattice, len_act_le _ (ball 0) _, len_colength j (by linarith), act_sup, len_sup_of_le (by simpa using deep i)] at b
  rw [len_lat_ball _ (by linarith), Bop.lattice] at a; simp only [Nat.card_unique] at b; grind

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {Y : Fibre n K} {A : Y.Pt → K.Sub Unit} {u b : Y.Pt → Bop K} {δ r : ℝ}

theorem eventually_close (h : Y.CutsOut A δ u b) (pos : 0 < δ) (rank : ∀ y, rk (A y) = r) (int : ∀ᶠ y in Y.gauss.mean.ae, (u y).lattice ≤ ball 0) {D} (mem : b ∈ Y.forms D) :
    ∀ᶠ θ in atTop, θ - 9 * δ * θ ≤ Y.gauss.length (-1) θ u ∧ ∀ (c c' : Bop K) (g : Y.Pt → Bop K), c' * c = 1 → c'.lattice ≤ ball (-1) → (∀ y, (c * g y).lattice ≤ ball 0) →
      (Y.gauss.mean fun y => exc (A y) (Bop.val (g y)).ker) ≤ δ → (1 - r - δ ≤ Y.gauss.mean fun y => rk (Bop.val (g y) - 1).ker) →
        (Y.gauss.mean fun y => len ((Bop.toMap !![c * g y * u y; b y]).act (ball 0) ⊓ ball (-1)) (ball θ)) ≤
          min (Y.gauss.length (-1) θ b) (Y.gauss.length (-1) θ fun y => c * g y * u y) + 9 * δ * θ := by
  have deep {D a} (m : a ∈ Y.forms D) {s} (l : s < Y.gauss.rank a) : ∀ᶠ θ in atTop, s * θ ≤ Y.gauss.length (-1) θ a :=
    (((Y.gauss.tendsto_length m _).eventually_const_le l).and (eventually_gt_atTop 0)).mono fun _ h => (le_div_iff₀ h.2).1 h.1
  have near := h.near; have unit := h.narrow.rank
  have low := Y.gauss.mean.mono (f := fun y => (u y).rank - r) (g := fun y => (b y).rank + dist ((Bop.val (u y)).preimage (A y)) (Bop.val (b y)).ker) fun y => by
    have := (Bop.val (u y)).excess_preimage_le₄ (A y) ⊥
    have := excess_triangle₄ (Bop.val (b y)).ker ((Bop.val (u y)).preimage (A y)) (Bop.val (u y)).ker
    have := excess_le_dist₂ (Bop.val (b y)).ker ((Bop.val (u y)).preimage (A y))
    have := rk_mono (le_sup_left (a := (Bop.val (b y)).ker) (b := (Bop.val (u y)).ker))
    have := rank y
    rw [dist_comm, Bop.rank, Bop.rank, Lin.Map.rk_image, Lin.Map.rk_image]; simp only [exc, top_sup_eq, sup_bot_eq, rk_bot] at *; linarith
  simp at low
  filter_upwards [deep h.narrow.mem (s := 1 - 2 * δ) (by linarith), deep mem (s := 1 - r - 3 * δ) (by unfold Frames.List.rank at *; linarith), eventually_ge_atTop 1,
    (tendsto_id.const_mul_atTop pos).eventually_ge_atTop (1 - r + 2 * δ)] with θ x y one big
  refine ⟨by nlinarith, fun c c' g inv d i kills fixes => ?_⟩
  have hi := Y.gauss.mean.mono (g := fun y => (θ + 1) * (1 - r + exc (A y) (Bop.val (g y)).ker + dist ((Bop.val (u y)).preimage (A y)) (Bop.val (b y)).ker))
    (fun y => (len_pair (c * g y) (u y) (b y) (A y) (zero_le_one.trans one)).trans (by rw [rank]; gcongr; intro x; simp +contextual)) (FilledFibreForms.bdd_len_inf_ball ..)
  have lo := Y.gauss.mean.mono_ae (int.mono fun y j => le_lenIn inv d (i y) j one)
  generalize (Y.gauss.mean fun y => len ((Bop.toMap !![c * g y * u y; b y]).act (ball 0) ⊓ ball (-1)) (ball θ)) = L at *
  simp at hi lo
  rw [← sub_le_iff_le_add, le_min_iff]; simp only [Frames.List.length, id] at *
  constructor <;> nlinarith

end

variable {n : ℕ} [NeZero n] {ι : Type} {C : ι → Chart n} {Q : Common C} [Q.Full] {A : Family C Unit} {δ r : ℝ}

omit [NeZero n] in
theorem exists_projector (mem : Q.Mem A) (rank : ∀ p y, rk (A p y) = r) (l : r ∈ Set.Icc 0 1) (pos : 0 < δ) : ∃ g : Tuple C,
    (Q.NearMap δ fun p y => Bop.val (g p y)) ∧ g.Above (-1) ∧ g.HasValuesOnCountablePart .univ ∧
      ∀ p, ((C p).mean fun y => exc (A p y) (Bop.val (g p y)).ker) ≤ δ ∧ 1 - r - δ ≤ (C p).mean fun y => rk (Bop.val (g p y) - 1).ker := by
  have mat {p} {a b : Type} [Finite a] [Finite b] (S) (f : Mat a b) : On S (Lin.Map.ofMat (L := (C p).K) f).graph := by
    convert (On S).comap (f := f.comp .fst - .snd) (Class.bot _); ext; simp [sub_eq_zero, Lin.Map.mem_graph]
  obtain ⟨X, ⟨-, x⟩, cross⟩ := Common.Near.exists_transverse mem.near (show 0 < δ / 6 by positivity) one_pos (r := 1 - r) (by simpa using l.2)
  simp [rank] at cross
  have bdd (p) : Bdd fun y => len (ball 0) (lat (Q.emb p X) ⊔ ball 1 ⊔ sub (A p y)) := bdd_len_of_twist 1 fun _ => le_sup_of_le_left (by simp)
  have big (p) := ((C p).mean.mono (f := fun _ => 1 - r - rk X) (fun y => by
    have := len_sub_le (ball 0) (ball 1) ⊥ (Q.emb p X ⊔ A p y) zero_le_one (by simp)
    grw [exc, sup_bot_eq, rk_sup_le, len_mono_right (Z := lat (Q.emb p X) ⊔ ball 1 ⊔ sub (A p y)) (Y := ball 1 ⊔ sub (Q.emb p X ⊔ A p y)) (ball 0) (by grw [lat, inf_le_left, Hom.map_sup]; order)] at this
    simp [len_ball_ball, rank] at this; linarith) (by fun_prop) (bdd p)).trans (cross p)
  obtain ⟨⟨S, s, a⟩, R, c, b⟩ := And.intro (Q.exists_on mem) (GaussianFoundations.exists_on X)
  obtain ⟨U, -, u, e⟩ := exists_along_on (a := Unit ⊕ Unit) (b := Unit) (s.union c) Set.countable_empty (by simp)
  choose G on int d using fun p y => e (.ofMat .inr) (slant (A p y) (Q.emb p X)) (mat _ _)
    (Class.sup _ (Class.map _ (On.mono (a p y) Set.subset_union_left)) (Class.map _ (On.mono ((Q.emb p).on b) Set.subset_union_right))) 1 one_pos
  choose g eq using fun p y => exists_bop_val_eq_of_act_ball_le (f := (G p y).comp (.ofMat .inl)) (le_trans (by simpa using act_mono (G p y) (map_ball_le .inl 0)) (int p y))
  have m p : ((C p).mean fun y => dist (G p y).graph (along (.ofMat .inr) (slant (A p y) (Q.emb p X)))) ≤ 2 * δ / 3 := by
    have := bdd p
    refine ((C p).mean.mono (g := fun y => 2 * len (ball 0) (lat (Q.emb p X) ⊔ ball 1 ⊔ sub (A p y))) fun y => ?_).trans ?_
    · grw [d, len_slant, slant, rk_sup_le, rk_map_le, rk_map_le]; simp [rank]; linarith
    have := cross p; simp; linarith
  have near := (((Common.NearMap.ofMat .inr).along ((mem.near.map _).sup ((Q.const X).near.map _))).trans m : Q.NearMap _ G)
  refine ⟨g, Common.Near.mono (Common.NearMap.comp near (.ofMat .inl)) (by linarith) (by simp [eq]), fun p y => le_trans (by simpa [Bop.lattice, eq] using act_mono (G p y) (map_ball_le .inl 0)) (int p y),
    ⟨U, by simp, u, fun p y => by rw [Bop.On, eq]; rw [Lin.Map.graph_comp]; exact Class.relComp _ (on p y) (mat _ _)⟩, fun p => ?_⟩
  simp only [eq]
  have := (C p).mean.mono (f := fun y => rk X - rk ((G p y).comp (.ofMat .inl) - 1).ker) fun y => le_trans (by
    rw [exc, ← (Q.emb p).rk_eq]; gcongr; exact le_sup_left) (excess_slant (A := A p y) (X := Q.emb p X) (G p y)).2
  exact ⟨((C p).mean.mono fun y => (excess_slant (G p y)).1).trans ((m p).trans (by linarith)), by have := add_le_add (this.trans (m p)) (big p); simp at this ⊢; linarith⟩

theorem shadows [Finite ι] (mem : Q.Mem A) (rank : ∀ p y, rk (A p y) = r) (l : r ∈ Set.Icc 0 1) (pos : 0 < δ) {u b : Tuple C} {ε} (le : 9 * δ ≤ ε)
    (h : ∀ p, letI := (C p).datum; (C p).Y.CutsOut (A p) δ (u p) (b p) ∧ (C p).IsForm (fun _ => ε) (u p) ∧ b p ∈ (C p).Y.ring) : Q.rational.Shadows b ε := Eventually.frequently <| by
  have key p := letI := (C p).datum; eventually_close (h p).1 pos (rank p)
    (by simpa [Chart.div, Fibre.height_standard] using (Fibre.integral_iff.2 (h p).2.1.1).vanishes.ae) (h p).2.2.choose_spec
  filter_upwards [eventually_all.2 key, eventually_ge_atTop 0] with θ key pθ η pη
  obtain ⟨g, near, above, ⟨U, -, count, on⟩, k⟩ := exists_projector mem rank l (lt_min (half_pos pη) pos)
  have low {t} (a : Bop Q.F) (h : a.lattice ≤ ball t) (p) : ∃ c : Bop (C p).K, Bop.val c = (Q.emb p).onMap (Bop.val a) ∧ c.lattice ≤ ball t :=
    have l := div_one t ▸ Absolute.Valued.divisible_map (Q.scales p) (a := Bop.val a) h
    ⟨.mk _ ⟨_, l⟩, rfl, l⟩
  choose c e₁ l₁ using low (t := 1) (Bop.power Q.F 1).1 (by simp [Bop.lattice])
  choose c' e₂ l₂ using low (t := -1) (Bop.power Q.F 1)⁻¹.1 (by simpa using (twist (-1)).mono (Bop.lattice_power_mul 1 (Bop.power Q.F 1)⁻¹.1).ge)
  have int (p y) : (c p * g p y).lattice ≤ ball 0 :=
    (Bop.lattice_mul ..).trans_le ((act_mono _ (above p y)).trans (by simpa [Bop.lattice, ← act_twist] using (twist (-1)).mono (l₁ p)))
  refine ⟨fun p y => c p * g p y, ((Common.NearMap.const (Bop.val (Bop.power Q.F 1).1)).comp near).mono (by simp) (by simp only [← e₁]; intros; rfl), int,
    ⟨U, by simp, count, fun p y => .mul (by rw [Bop.On, e₁, ← Hom.map_graph]; exact (Q.emb p).on (Bop.on_power ..)) (on p y)⟩, fun p => ⟨u p, (h p).2.1, ?_, ?_⟩⟩
  · exact le_trans (by gcongr) (key p).1
  refine ((key p).2 (c p) (c' p) (g p) (Bop.ext ?_) (l₂ p) (int p) ((k p).1.trans inf_le_right) (le_trans (by gcongr; simp) (k p).2)).trans' (le_of_eq ?_) |>.trans
    (add_le_add le_rfl (by gcongr))
  · have := congr((Q.emb p).onMap (Bop.val $((Bop.power Q.F 1).inv_mul)))
    simp only [_root_.map_mul, e₁, e₂] at this ⊢; simpa [-Bop.val_power] using this
  unfold Chart.length; congr! 6; ext i j : 1; fin_cases i <;> simp

end SteinbergForms.Canonical.ChartLimitComparison
