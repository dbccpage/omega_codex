import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SlopeAdditivityPrice
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.Sections
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.RankOneReduction
import Gln.GaussianModel.Foundations.Graphs.Excess
import Gln.GaussianModel.Foundations.Slopes.Packing

noncomputable section
namespace GaussianFoundations.Rules
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {J : L.Place → ℝ}

theorem excMod_perm (i : Integrable J) (p : 0 ≤ᵐ[volume] J) (g) (X Y : L.Sub ι) : excMod J (perm g X) (perm g Y) = excMod J X Y := by
  have c {X Y : L.Sub ι → L.Sub ι} := continuous_excMod i p (X := X) (Y := Y)
  revert X; refine eq_of_eq_on_bundle₂ (fun X x => ?_) (c (by fun_prop) (by fun_prop)) (c (by fun_prop) (by fun_prop))
  revert Y; refine eq_of_eq_on_bundle₂ (fun Y y => ?_) (c (by fun_prop) (by fun_prop)) (c (by fun_prop) (by fun_prop))
  rw [excMod_eq i p x y, excMod_eq i p (by simpa) (by simpa), ← move_sheaf, ← move_sheaf, ← Hom.map_sup, lenMod_move, Emb.rk_eq]

theorem excMod_pack (i : Integrable J) (p : 0 ≤ᵐ[volume] J) {Φ : L.Sub (ι ⊕ Unit)} (h : IsPacking Φ) (n : Neutral Φ) {S : Set Site} (cS : S.Countable)
    (o : On S Φ) {X Y : L.Sub ι} (oX : On Sᶜ X) (oY : On Sᶜ Y) (y : Bdl Y) : excMod J (pack Φ X) (pack Φ Y) = excMod J X Y / Nat.card ι := by
  refine closure_minimal (s := {B | Bdl B ∧ On Sᶜ B}) (t := {X | excMod J (pack Φ X) (pack Φ Y) = excMod J X Y / Nat.card ι}) (fun X ⟨x, oX⟩ => ?_)
    (isClosed_eq (continuous_excMod i p (by fun_prop) (by fun_prop)) ((continuous_excMod i p (by fun_prop) (by fun_prop)).div_const _))
    (mem_closure_subbundles_on_compl cS oX)
  have ind {X : L.Sub ι} (k : On Sᶜ X) := (On.indep_compl o k).symm
  have b {X : L.Sub ι} (x : Bdl X) := Bdl.pack n.1 x
  have e {X : L.Sub ι} (x : Bdl X) (k : On Sᶜ X) : sheaf (pack Φ X) = pack (sheaf Φ) (sheaf X) := by
    simpa [x, n.1] using (sheaf_sat_eq_iff (F := pack (sheaf Φ) (sheaf X))).2 (by simp [h.height_pack n (apart_sheaf (ind k)), x, n.1, h.ht_pack n x (ind k)])
  have : sheaf (pack Φ X) ⊔ sheaf (pack Φ Y) = pack (sheaf Φ) (sheaf X ⊔ sheaf Y) := Sheaf.eq_of_le
    (by rw [e x oX, e y oY]; exact sup_le (pack_mono le_sup_left) (pack_mono le_sup_right))
    (by simp [x, y, b, n.1, h.packs.pack_sup (ind oX).base (ind oY).base]) (by
      rw [h.height_pack n ((apart_sheaf (ind oX)).sup_left (apart_sheaf (ind oY))), height_sheaf_sup x y, height_sheaf_sup (b x) (b y), ← h.packs.pack_inf,
        h.ht_pack n x (ind oX), h.ht_pack n y (ind oY), h.ht_pack n (Bdl.inf x y) (ind (by in_class)), sub_div, add_div])
  rw [Set.mem_ofPred_eq, excMod_eq i p x y, excMod_eq i p (b x) (b y), this, h.lenMod_pack n ((apart_sheaf (ind oX)).sup_left (apart_sheaf (ind oY))),
    h.rk_pack (ind oY)]; ring

variable [RegularDivisors L] {c : Curve L Z} {A B X : L.Sub Unit} {F G : L.Sheaf Unit} {w : ℝ}

theorem rk_Γ_van (σ : Sections c.C c.A) (d : σ.Dom (sheaf B)) (b : Bdl B) (r : c.Regular J) {k : ℕ} (l : w ≤ k) :
    rk (σ.Γ k (sheaf B) ⊓ (σ.van k J).left Unit ⊓ (σ.T k w).left Unit) = h0 ⊥ B (w - ∫ v, J v) := by
  obtain ⟨S, cS, o⟩ := exists_on B
  obtain ⟨I, dom, t, off⟩ := Vanishing.exists_dom σ r cS
  obtain p | p := le_total w 0
  · simp [σ.T_eq_bot p, h0_of_nonpos B (sub_nonpos.2 (p.trans (integral_nonneg_of_ae t.nonneg)))]
  have a n {X : L.Sub Unit} (o : On S X) := (Lies.apart_compl (lies_sheaf o) (off n)).symm
  have lim : Tendsto (fun n => H0 ⊥ (I n • sheaf B) w) atTop (𝓝 (rk (σ.Γ k (sheaf B) ⊓ (σ.van k J).left Unit ⊓ (σ.T k w).left Unit))) :=
    ((continuous_rk.tendsto _).comp ((tendsto_const_nhds.inf_nhds (σ.vanLaws.tendsto dom t k)).inf_nhds tendsto_const_nhds)).congr fun n => by
      rw [smul_sheaf (a n o), pow_unit, ← σ.rk_inf_T (Class.inf _ d (dom n)) p l, σ.Γ_inf k d (dom n)]; rfl
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto' lim (by simpa using (t.H0 (∫ v, J v)).add_const (h0 ⊥ B (w - ∫ v, J v))) fun n => ?_
    have := H0_product_le (I n) (sheaf B) (∫ v, J v) (w - ∫ v, J v)
    rw [← H0_reindex (.punitProd Unit) bot_le, ← smul_def, reindex_bot, add_sub_cancel, H0_bot_sheaf b] at this
    nlinarith [rk_le_one (sat (sheaf B)), rk_le_one (sat (I n)), h0_bot_nonneg B (w - ∫ v, J v), H0_nonneg (bot_le (a := I n)) (∫ v, J v)]
  · have x := subbundle_peak B (w - ∫ v, J v); have le := sheaf_mono b (peak_le B (w - ∫ v, J v)); have oX := on_peak o (w - ∫ v, J v)
    rw [h0_eq_peak]; generalize peak B (w - ∫ v, J v) = X at *
    refine le_trans (le_of_eq (by ring)) (le_of_tendsto_of_tendsto' (((t.cork.const_sub 1).mul_const (w * rk X - ht X)).sub (t.height.const_mul (rk X))) lim
      fun n => le_trans (le_of_eq ?_) (le_H0 bot_le (smul_le_smul_right (a n o) le) w))
    rw [rk_smul (a n oX), height_smul (a n oX)]; simp [x, sheafCorank]; ring

variable (c) in
structure Frame where
  k : ℕ
  Φ : L.Sub (Fin k ⊕ Unit)
  S : Set Site
  packing : IsPacking Φ
  const : c.C Φ
  countable : S.Countable
  on : On S Φ
  disjoint : Disjoint S c.σ.sites

omit [RegularDivisors L]

variable (c) in
theorem exists_frame {k : ℕ} (p : 0 < k) {R : Set Site} (n : R.Countable) : ∃ f : Frame c, f.k = k ∧ Disjoint f.S R := by
  have := Fin.pos_iff_nonempty.1 p
  obtain ⟨Φ, h, const, o⟩ := c.C.ample.exists_packing (Fin k) (c.σ.countable.union n)
  obtain ⟨S, d, cS, o⟩ := On.exists_countable o
  rw [Set.subset_compl_iff_disjoint_right, Set.disjoint_union_right] at d
  exact ⟨⟨k, Φ, S, h, const, cS, o, d.1⟩, rfl, d.2⟩

namespace Frame
variable (f : Frame c) {U V : L.Sub (Fin f.k × Unit)}

def sites : Set Site := c.σ.sites ∪ f.S

def put (U : L.Sub (Fin f.k × Unit)) : L.Sub Unit := pack f.Φ (U.reindex (.prodPUnit _))

theorem pos : (0 : ℝ) < f.k := Nat.cast_pos.2 (Fin.pos_iff_nonempty.2 f.packing.nonempty)
theorem indep {X : L.Sub ι} (o : On f.Sᶜ X) : Indep X f.Φ := (On.indep_compl f.on o).symm
theorem off {X : L.Sub ι} (o : On c.σ.sites X) : On f.Sᶜ X := On.compl o f.disjoint
theorem sub_σ : f.sitesᶜ ⊆ c.σ.sitesᶜ := Set.compl_subset_compl.2 Set.subset_union_left
theorem sub_S : f.sitesᶜ ⊆ f.Sᶜ := Set.compl_subset_compl.2 Set.subset_union_right
theorem on_pack {X} (o : On c.σ.sites X) : On f.sites (pack f.Φ X) := Class.pack _ (On.inr f.on) (On.inl o)

theorem place_left_eq_pack (X : L.Sub (Fin f.k)) : f.put (X.left Unit) = pack f.Φ X := by unfold put; congr 1; ext; simp
theorem place_right_eq_self (o : On f.sitesᶜ X) : f.put (X.right _) = X := by
  refine .trans ?_ ((f.packing.packs.pack_pow (f.indep (On.mono o f.sub_S)).symm).trans (pow_unit X))
  unfold put; congr 1; ext; simp

theorem place_inf₂ : f.put (U ⊓ V) = f.put U ⊓ f.put V := f.packing.packs.pack_inf (U.reindex _) (V.reindex _)
theorem place_sup (u : On f.Sᶜ U) (v : On f.Sᶜ V) : f.put (U ⊔ V) = f.put U ⊔ f.put V := by
  simp only [put, reindex_eq_map, Lin.Sub.map_sup]; exact f.packing.packs.pack_sup (f.indep (by in_class)).base (f.indep (by in_class)).base

theorem rank_place (u : On f.Sᶜ U) : f.k * rk (f.put U) = rk U := by rw [put, f.packing.rk_pack (f.indep (by in_class))]; simp [mul_div_cancel₀ _ f.pos.ne']
theorem mul_exc_put_put (u : On f.Sᶜ U) (v : On f.Sᶜ V) : f.k * exc (f.put U) (f.put V) = exc U V := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← place_inf₂, mul_sub, f.rank_place u, f.rank_place (by in_class)]

abbrev Dom : Class (Core.lin L) := c.C.sheavesOff c.A f.sites

def sec (F : L.Sheaf Unit) : L.Sub Unit := f.put (c.σ.Γ f.k F)

theorem dom (h : f.Dom F) : c.σ.Dom F := Constants.sheavesOff_anti Set.subset_union_left h
theorem off_Γ (h : f.Dom F) : On f.Sᶜ (c.σ.Γ f.k F) := On.mono (c.σ.on_Γ h.2) (Set.union_subset f.disjoint.subset_compl_left f.sub_S)
theorem sec_inf (h : f.Dom F) (h' : f.Dom G) : f.sec (F ⊓ G) = f.sec F ⊓ f.sec G := by rw [sec, c.σ.Γ_inf _ (f.dom h) (f.dom h'), place_inf₂]; rfl
theorem sec_mono (h : f.Dom F) (h' : f.Dom G) (l : F ≤ G) : f.sec F ≤ f.sec G := by rw [← inf_eq_left, ← f.sec_inf h h', inf_eq_left.2 l]
theorem rk_sec (h : f.Dom F) : f.k * rk (f.sec F) = H0 ⊥ F f.k := (f.rank_place (f.off_Γ h)).trans (c.σ.rk_Γ (f.dom h))
theorem sec_const (h : c.C X) (o : On f.sitesᶜ X) : f.sec (sheaf X) = X := by rw [sec, c.σ.Γ_const _ h (On.mono o f.sub_σ), f.place_right_eq_self o]

theorem perm_sec {g : Equiv.Perm Site} (h : ∀ s ∈ f.sites, g s = s) (F) : perm g (f.sec F) = f.sec (move g F) := by
  simp [sec, put, c.σ.Γ_move _ _ fun s m => h s (.inl m), On.fixed f.on fun s m => h s (.inr m)]

def Good : Class L := (c.Reg ⊓ On f.sitesᶜ) ⊓ Bdl

theorem dom_sheaf (h : f.Good B) : f.Dom (sheaf B) := Constants.sheavesOff_sheaf h.1.1 h.1.2

theorem sec_le (b : f.Good B) (x : f.Good X) (h : h0 ⊥ (B ⊔ X) f.k ≤ h0 ⊥ X f.k) : f.sec (sheaf B) ≤ f.sec (sheaf X) := by
  have s := f.Good.sup b x
  have m {X} (x : f.Good X) l := f.sec_mono (f.dom_sheaf x) (f.dom_sheaf s) (sheaf_mono s.2 l)
  refine (m b le_sup_left).trans (eq_of_le_of_rk_le (m x le_sup_right) (le_of_mul_le_mul_left ?_ f.pos)).ge
  rwa [f.rk_sec (f.dom_sheaf s), f.rk_sec (f.dom_sheaf x), H0_bot_sheaf s.2, H0_bot_sheaf x.2]

theorem exists_greatest (A : L.Sub Unit) : ∃ X, (f.Good X ∧ X ≤ A) ∧ ∀ B, f.Good B → B ≤ A → f.sec (sheaf B) ≤ f.sec (sheaf X) := by
  let P := c.Reg ⊓ On f.sitesᶜ
  let S : Super (L.Sub Unit) := {
    P X := P X ∧ (inside A).P X
    d := (inside A).d
    nonempty := ⟨⊥, by simp [inside]⟩
    sup h k := ⟨P.sup h.1 k.1, (inside A).sup h.2 k.2⟩
    inf h k := ⟨P.inf h.1 k.1, (inside A).inf h.2 k.2⟩
    super h k := (inside A).super h.2 k.2
    bounded := (inside A).bounded.imp fun _ h X k => h X k.2
    closed t := by
      simp only [and_assoc]; exact ((Constants.closed_regular Unit).inter (On.closed f.sitesᶜ Unit)).inter ((inside A).closed t) }
  obtain ⟨p, x, l⟩ := S.best_mem f.k
  refine ⟨_, ⟨⟨p, x⟩, l⟩, fun B b l' => f.sec_le b ⟨p, x⟩ ?_⟩
  have g := f.Good.sup b ⟨p, x⟩; have s := isSubbundlePair_bot g.2
  refine le_trans (le_of_eq ?_) (((S.le_H ⟨⟨Constants.regular_step s (by simp) g.1.1 (-f.k), on_step s (by simp) g.1.2 _⟩, bundle_step s _,
    (step_le s _).trans (sup_le l' l)⟩ f.k).trans_eq (S.H_eq _)).trans (le_h0_bot x le_rfl _))
  simpa [S, inside] using h0_step s (-f.k)

def Γ (A : L.Sub Unit) : L.Sub Unit := f.sec (sheaf (f.exists_greatest A).choose)

theorem le_Γ (b : f.Good B) (l : B ≤ A) : f.sec (sheaf B) ≤ f.Γ A := (f.exists_greatest A).choose_spec.2 B b l
theorem exists_Γ (A) : ∃ B, (f.Good B ∧ B ≤ A) ∧ f.Γ A = f.sec (sheaf B) := ⟨_, (f.exists_greatest A).choose_spec.1, rfl⟩

theorem Γ_eq (b : f.Good B) (l : B ≤ A) (h : h0 ⊥ B f.k = h0 ⊥ A f.k) : f.Γ A = f.sec (sheaf B) := by
  obtain ⟨X, x, e⟩ := f.exists_Γ A
  exact (e.trans_le (f.sec_le x.1 b (h ▸ h0_bot_mono (sup_le x.2 l) le_rfl))).antisymm (f.le_Γ b l)

theorem Γ_mono : Monotone f.Γ := fun A _ l => (f.exists_Γ A).elim fun _ h => h.2.trans_le (f.le_Γ h.1.1 (h.1.2.trans l))

theorem Γ_inf (A B) : f.Γ (A ⊓ B) = f.Γ A ⊓ f.Γ B := by
  obtain ⟨X, x, e⟩ := f.exists_Γ A; obtain ⟨Y, y, e'⟩ := f.exists_Γ B
  refine (f.Γ_mono.map_inf_le ..).antisymm ?_
  rw [e, e', ← f.sec_inf (f.dom_sheaf x.1) (f.dom_sheaf y.1), ← sheaf_inf x.1.2 y.1.2]; exact f.le_Γ (f.Good.inf x.1 y.1) (inf_le_inf x.2 y.2)

theorem perm_Γ {g : Equiv.Perm Site} (h : ∀ s ∈ f.sites, g s = s) (A) : perm g (f.Γ A) = f.Γ (perm g A) := by
  have k {g : Equiv.Perm Site} (h : ∀ s ∈ f.sites, g s = s) (A) : perm g (f.Γ A) ≤ f.Γ (perm g A) := by
    obtain ⟨X, ⟨x, l⟩, e⟩ := f.exists_Γ A
    rw [e, f.perm_sec h, move_sheaf]
    refine f.le_Γ ⟨⟨Constants.regular_perm g x.1.1, ?_⟩, (subbundle_perm_iff g).2 x.2⟩ (by simpa)
    simpa only [Set.image_compl_eq g.bijective, Site.image_of_fix h] using On.image x.1.2 g
  exact (k h A).antisymm (by simpa using (perm g).le_iff.2 (k (g := g⁻¹) (fun s m => Equiv.Perm.inv_eq_iff_eq.2 (h s m).symm) (perm g A)))

end Frame
end GaussianFoundations.Rules
