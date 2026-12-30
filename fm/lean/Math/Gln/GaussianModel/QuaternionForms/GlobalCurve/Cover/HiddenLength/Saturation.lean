import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.HiddenLength.HiddenPoles

noncomputable section
namespace QuaternionForms.Global.Export.Hidden
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory
open GaussianFoundations.Sheaf hiding Apart Lies move len box
open GaussianFoundations.Places hiding law
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {M : Model N} {ι κ : Type} [Finite ι] [Finite κ]
  {L : Type} [CField L] {φ : OpsIn L Λ} {α : Translations L Z} {F G : Λ.Sheaf ι} {ε : ℝ}

def loc (F : Λ.Sheaf ι) : ℝ := ∫ v, locLen F v

@[simp] theorem loc_sheaf (X : Λ.Sub ι) : loc (sheaf X) = 0 := by simp [loc]

theorem ofReal_loc (F : Λ.Sheaf ι) :
    .ofReal (loc F) = ∫⁻ x, .ofReal (tail F x.1 x.2 - sheafCorank F) ∂(volume : Measure Λ.Place).prod (volume.restrict (.Ioi 0)) := by
  rw [lintegral_prod _ (by fun_prop), lintegral_tail, loc, integral_locLen]

theorem loc_anti (l : F ≤ G) (s : sat G ≤ sat F) : loc G ≤ loc F := by
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ loc F from integral_nonneg (locLen_nonneg F)), ofReal_loc, ofReal_loc]
  gcongr
  exacts [tail_anti l .., sub_le_sub_left (rk_mono s) _]

theorem loc_exact (f : Mat ι κ) (l : F ≤ G) (s : sat G ≤ sat F) :
    loc F - loc G = (loc (F ⊓ ker f) - loc (G ⊓ ker f)) + (loc (F.map f) - loc (G.map f)) := by
  simp only [loc, ← integral_sub (integrable_locLen _) (integrable_locLen _)]
  exact (integral_congr_ae (locLen_exact f l s)).trans (integral_add ((integrable_locLen _).sub (integrable_locLen _)) ((integrable_locLen _).sub (integrable_locLen _)))

theorem loc_map_le (f : Mat ι κ) (F : Λ.Sheaf ι) : loc (F.map f) ≤ loc F + loc ((sheaf (sat F)).map f) := by
  have s := sat_sheaf (isBundle_sat F)
  linarith [loc_exact f (le_sheaf_sat F) s.le, loc_sheaf (sat F), loc_anti (inf_le_inf_right (ker f) (le_sheaf_sat F)) (by simp [s])]

theorem loc_eq_zero (h : ∀ v, image v F = ⊤) : loc F = 0 := by
  have t v a : tail F v a = sheafCorank F := le_antisymm ((tail_le_share ..).trans (by simp [Places.share, h])) (corank_le_tail ..)
  simp [loc, locLen, t]

theorem exists_deep {I : Λ.Sheaf Unit} (h : M.presented I) (t : sat I = ⊤) (l : ∀ v a, tail F v a - sheafCorank F ≤ tail I v a) (e : 0 < ε) :
    ∃ J : Λ.Sheaf Unit, M.presented J ∧ sat J = ⊤ ∧
      ∫⁻ x, .ofReal ((tail F x.1 x.2 - sheafCorank F) * (1 - tail J x.1 x.2)) ∂(volume : Measure Λ.Place).prod (volume.restrict (.Ioi 0)) ≤ .ofReal ε := by
  have pow (n : ℕ) : ∃ J : Λ.Sheaf Unit, M.presented J ∧ sat J = ⊤ ∧ ∀ v a, 1 - tail J v a = (1 - tail I v a) ^ n := by
    induction n with
    | zero => exact ⟨⊤, by simp⟩
    | succ n i =>
      obtain ⟨J, k, s, e⟩ := i
      obtain ⟨g, a⟩ := Sheaf.exists_apart J I
      exact ⟨_, M.presented.inf k (Model.Presented.copy h g), by simp [s, t], by simp [tail_inf a, e, pow_succ]⟩
  have := tendsto_lintegral_of_dominated_convergence (f := 0) (F := fun n (x : Λ.Place × ℝ) => .ofReal ((tail F x.1 x.2 - sheafCorank F) * (1 - tail I x.1 x.2) ^ n)) _
    (by fun_prop) (fun n => .of_forall fun x => ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (sub_nonneg.2 (corank_le_tail ..)) (pow_le_one₀ (by simp) (by simp))))
    ((ofReal_loc F).symm.trans_ne (by simp)) (.of_forall fun x => by
      obtain z | z := (sub_nonneg.2 (corank_le_tail F x.1 x.2)).eq_or_lt
      · simp [← z]
      simpa using ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (sub_lt_self 1 (z.trans_le (l ..)))).const_mul (tail F x.1 x.2 - sheafCorank F)))
  obtain ⟨n, k⟩ := (this.eventually_le_const (u := .ofReal ε) (by simpa)).exists
  obtain ⟨J, a, b, c⟩ := pow n
  exact ⟨J, a, b, by simpa only [c]⟩

theorem loc_inf_pow {I J : Λ.Sheaf Unit} (a : Sheaf.Apart I F) (b : Sheaf.Apart I (sheaf (sat F))) (l : ∀ v a, tail J v a ≤ tail I v a) (e : 0 ≤ ε)
    (h : ∫⁻ x, .ofReal ((tail F x.1 x.2 - sheafCorank F) * (1 - tail J x.1 x.2)) ∂(volume : Measure Λ.Place).prod (volume.restrict (.Ioi 0)) ≤ .ofReal ε) :
    loc (F ⊓ I.pow ι) ≤ loc (sheaf (sat F) ⊓ I.pow ι) + ε := by
  have z : 0 ≤ loc (sheaf (sat F) ⊓ I.pow ι) := integral_nonneg (locLen_nonneg _)
  have s := sat_sheaf (isBundle_sat F)
  grw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add z e, ← h, ofReal_loc, ofReal_loc, ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun x => le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  have := corank_le_tail F x.1 x.2
  simp only [tail_inf_pow a, tail_inf_pow b, tail_sheaf, sheafCorank, Hom.map_inf, s] at this ⊢
  nlinarith [l x.1 x.2]

theorem sheaf_inf_ker {X : Λ.Sub ι} {m : Mat ι κ} (b : Bdl X) (h : ∀ x ∈ X, m.app x = 0 → x = 0) : (sheaf X : Λ.Sheaf ι) ⊓ ker m = ⊥ :=
  sat_eq_bot.1 (bot_unique fun x k => by simp only [Hom.map_inf, sat_sheaf b] at k; exact h x k.1 (by simpa using k.2))

theorem tail_le_map {m : Mat ι κ} (h : (sheaf (sat F) : Λ.Sheaf ι) ⊓ ker m = ⊥) (v a) : tail F v a - sheafCorank F ≤ tail (F.map m) v a := by
  refine (tail_le_of_injective m (G := F.map m) (le_antisymm ?_ (le_inf (le_sheaf_sat F) (Lin.Sub.map_le_iff.1 le_rfl))) v a).trans (sub_le_self _ (sheafCorank_nonneg _))
  rintro x ⟨a, y, b, c⟩
  have := h.le (x := y - x) ⟨sub_mem (H := sheaf (sat F)) (le_sheaf_sat F b) a, by simp [c]⟩
  exact sub_eq_zero.1 this ▸ b

theorem exists_apart_col (x : κ → L) (u : ι → L) (F : Λ.Sheaf ι) :
    ∃ g : 𝔖, Sheaf.Apart (sheaf (col φ (g • x))) F ∧ Sheaf.Apart (sheaf (col φ (g • x))) (sheaf (sat F)) ∧ g • x ⫫ u := by
  obtain ⟨S, c, l⟩ := Laurent.exists_lies (x, u)
  obtain ⟨T, n, sub, f, o⟩ := Site.exists_large ((Site.eventually_subset c).and <| (Sheaf.eventually_lies F).and (eventually_on (col φ x)))
  obtain ⟨g, -, k⟩ := GaussianFoundations.exists_copy Set.countable_empty n n (by simp)
  have := lies_sheaf (On.image o g)
  rw [← col_smul] at this
  exact ⟨g, (Sheaf.Lies.apart f this k).symm, (Sheaf.Lies.apart (lies_sheaf (Sheaf.Lies.on_sat f)) this k).symm,
    ((lies_prod.1 (l.mono sub)).2.apart ((lies_prod.1 (l.mono sub)).1.image g) k).symm⟩

theorem exists_quotient {u : ι → L} {x : κ → L} {o i j} {c : Lˣ} (f : M.presented F) (s : sat F = col φ u) (one : u o = 1) (r : ∀ l, Regular φ (u l))
    (g : M.Good (col φ x)) (xi : x i = 1) (xj : ↑c = x j) (reg : ∀ l, Regular φ (x l)) (com : x ⫫ u)
    (deep : loc (F ⊓ ((sheaf (col φ x)).map (coord j)).pow ι) ≤ loc (sheaf (sat F) ⊓ ((sheaf (col φ x)).map (coord j)).pow ι) + ε) :
    ∃ G, M.presented G ∧ sat G = col φ u ∧ loc (G.map (coord o)) ≤ ε := by
  have bu : Bdl (col φ u) := s ▸ isBundle_sat F
  replace com l : Commute (↑c⁻¹ : L) (u l) := .units_inv_left (xj ▸ ((com.apply j).symm.apply l).symm.comm)
  let m : Mat (κ × ι) ι := .pull (j, ·)
  let w (q : κ × ι) := x q.1 * u q.2
  have bl : Bdl ((col φ x).left ι) := Bdl.left g.bdl
  have im (G : Λ.Sheaf ι) : ((sheaf (col φ x)).left ι ⊓ G.comap m).map m = G ⊓ ((sheaf (col φ x)).map (coord j)).pow ι := by
    ext y; simp only [mem_inf, mem_pow, mem_coord]
    refine ⟨fun ⟨z, k, e⟩ => e ▸ ⟨k.2, fun l => ⟨_, mem_left.1 k.1 l, by simp [m]⟩⟩, fun ⟨a, b⟩ => ?_⟩
    choose z k e using b
    exact ⟨fun q => z q.2 q.1, ⟨mem_left.2 k, by simpa [m, e]⟩, by simp [m, e]⟩
  have cw : (col φ x).left ι ⊓ (col φ u).comap m = col φ w := by
    have k l t : φ ↑c⁻¹ (φ (u l) t) = φ (u l) (φ ↑c⁻¹ t) := by simp only [← Op.mul_apply, ← map_mul, (com l).eq]
    have k' l t : φ c (φ (u l) t) = φ (u l) (φ c t) := by simp only [← Op.mul_apply, ← map_mul, (Commute.units_inv_left_iff.1 (com l)).eq]
    ext y; simp only [mem_inf, mem_left, Lin.Sub.mem_comap, mem_col, m, Mat.pull_app, w, Prod.forall, map_mul, Op.mul_apply]
    refine ⟨fun ⟨a, t, b⟩ => ⟨φ ↑c⁻¹ t, fun n l => ?_⟩, fun ⟨t, a⟩ => ⟨fun l => ⟨_, (a · l)⟩, φ c t, by simp [← a, ← xj, k']⟩⟩
    obtain ⟨z, a⟩ := a l
    rw [← k, b, ← a, ← a, ← xj, ← Op.mul_apply (y := φ c), ← map_mul]; simp
  let G := (sheaf (col φ x)).left ι ⊓ F.comap m
  have sG : sat G = col φ w := by simp [G, sat_sheaf g.bdl, s, cw]
  have bw : Bdl (col φ w) := sG ▸ isBundle_sat G
  have z : (sheaf (col φ x)).left ι ⊓ ker m = ⊥ := sheaf_left (κ := ι) g.bdl ▸ sheaf_inf_ker bl fun y a b => funext fun ⟨n, l⟩ => by
    obtain ⟨t, a⟩ := mem_col.1 (mem_left.1 a l)
    have : φ (↑c⁻¹ * c) t = 0 := by rw [map_mul, Op.mul_apply, xj, a, show y (j, l) = 0 by simpa [m] using congrFun b l, map_zero]
    simp [← a, show t = 0 by simpa using this]
  have sw : sheaf (sat G) = (sheaf (col φ x)).left ι ⊓ (sheaf (sat F)).comap m := by rw [sG, ← cw, sheaf_inf bl (Bdl.comap bu), sheaf_left g.bdl, sheaf_comap _ bu, s]
  have small : loc G ≤ ε := by
    have a := loc_exact m (le_sheaf_sat G) (sat_sheaf_le _)
    rw [loc_sheaf, sw, im, im, inf_right_comm, z, inf_right_comm _ _ (ker m), z] at a
    simp only [bot_inf_eq] at a; linarith
  refine ⟨G.map (.pull (i, ·)), M.presented.map (M.presented.inf (M.presented.left g.presented) (M.presented.comap f)), ?_, ?_⟩
  · rw [Hom.map_map, sG]; ext y; rw [mem_col]
    refine ⟨fun ⟨z, a, b⟩ => (mem_col.1 a).imp fun t a l => ?_, fun ⟨t, a⟩ => ⟨_, mem_col.2 ⟨t, fun _ => rfl⟩, by simp [w, xi, a]⟩⟩
    simpa [← b, w, xi] using a (i, l)
  · rw [show (G.map (.pull (i, ·))).map (coord o) = G.map (coord (i, o)) by ext; simp]
    grw [loc_map_le, small, loc_eq_zero, add_zero]
    intro v; rw [image_map, sG, image_sheaf v bw]
    exact val_col (fun q v => let ⟨_, a⟩ := reg q.1 v; let ⟨_, b⟩ := r q.2 v; ⟨_, map_mul φ .. ▸ a.mul b⟩) (by simp [w, xi, one]) v

theorem exists_saturated [Large Λ] (p : φ.PresentsCover N α) {u : ι → L} {o} (one : u o = 1) (t : ∀ i, M.tame (φ (u i)).graph) (r : ∀ i, Regular φ (u i)) (e : 0 < ε) :
    ∃ F, M.presented F ∧ sat F = col φ u ∧ loc (F.map (coord o)) ≤ ε := by
  obtain ⟨F, f, s⟩ : M.tame (col φ u) := M.tame.map (M.tame.inter fun i => M.tame.comap (t i))
  obtain ⟨J, j, top, deep⟩ := exists_deep (M.presented.map (f := coord o) f)
    (top_unique fun y _ => by rw [Hom.map_map, s]; exact mem_coord.2 ⟨_, mem_col.2 ⟨y (), fun _ => rfl⟩, by simp [one]⟩)
    (tail_le_map (sheaf_inf_ker (isBundle_sat F) fun x m z => by
      obtain ⟨m, k⟩ := mem_col.1 (s.le m)
      simp [funext_iff, ← k, show m = 0 by simpa [← k, one] using congrFun z ()])) e
  obtain ⟨κ, _, x, i, j, good, ent, xi, unit, l⟩ := exists_operator p j top
  obtain ⟨g, a, b, c⟩ := exists_apart_col (φ := φ) x u F
  obtain ⟨d, xj⟩ : IsUnit ((g • x) j) := by simpa
  refine exists_quotient (i := i) f s one r (by rw [col_smul]; exact good.copy g) (by simp [xi]) xj (fun l => regular_entire p (by simp [ent])) c (loc_inf_pow ((ApartFrom _).map a) ((ApartFrom _).map b) (fun v a => ?_) e.le deep)
  rw [col_smul, ← move_sheaf, ← Hom.map_map, tail_move]; exact tail_anti l ..

end QuaternionForms.Global.Export.Hidden
