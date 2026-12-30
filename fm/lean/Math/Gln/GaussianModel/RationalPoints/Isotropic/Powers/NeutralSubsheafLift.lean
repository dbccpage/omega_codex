import Gln.GaussianModel.RationalPoints.Isotropic.Powers.Naturality
import Gln.GaussianModel.RationalPoints.Isotropic.Powers.CoefficientMaps

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub Filter Topology Construction Construction.Flat
variable {L L' : Lin} [World L] [World L'] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [Finite ι]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] {W : Stages c U I} {𝒰 : Ultrafilter I} {k : Type} [Field k] {K : Lin} [Ranked K] [Module k K.M]
  [Linear k K] {F : FlatSheaf k U K}

variable (F) in
def neutral : Class K :=
  ⟨fun Y => ∀ x, F.Neutral x Y, fun _ => Class.top _, fun h k x => Class.inf _ (h x) (k x), fun h x => Class.map _ (h x), fun h x => Class.comap _ (h x)⟩

theorem neutral_le : neutral F ≤ finite F := fun _ _ _ h x => (h x).1

theorem closed_neutral' : (neutral F).Closed := fun ι _ =>
  (Set.ofPred_forall _).symm.subst (isClosed_iInter fun x => F.closed_neutral (x := x) ι)

variable [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] [FiniteDimensional ℝ U] (e : Eval W 𝒰) (Λ : CopyLimit 𝒰 L L') {Γ : W.Limit 𝒰 k K} (G : Γ.Gives F)
  {S : Set Site}

def Eval.lifted : Class L' := ((e.emb Λ G).restrict neutral_le).range

theorem Lists.in_on_of (l : Lists W 𝒰) (h : ∀ n j, (W n j).Lies S) (n) : (l.pieces n).StageInClass (On S) := fun j =>
  ⟨(l.lifts n j).fits.on_ev (Vars.moving_of_subsheaf (W n j).sh_lo) (h n j).1 (h n j).2, (l.lifts n j).fits.on_ev (Vars.moving_of_subsheaf (W n j).sh_hi) (h n j).1 (h n j).3⟩

theorem Lists.h1_le (l : Lists W 𝒰) (n) : (l.pieces n).h1 (l.pieces n).lo (l.pieces n).hi 0 ≤ (W n).defect (l.probe n) :=
  (l.pieces n).sum_le fun j => le_add_of_nonneg_of_le ((W n j).fin_lo.h0_nonneg (W n j).fin_hi (W n j).lo_le_hi ..) <| by
    rw [Piece.h1, (l.lifts n j).h1_eq ((W n j).subq _)]; simp [neg_add_eq_sub]

include G in
theorem neutral_of_lists {X : W.Family ι} (has : W.Has X) (h : ∀ x, ∃ l : Lists W 𝒰, (∀ n, l.probe n = x) ∧ (∀ n j, Bdl (l.ev n j (X n j))) ∧
    ∃ a : I → ℝ, Tendsto a 𝒰 (𝓝 0) ∧ ∀ n, (l.pieces n).ht (fun j => l.ev n j (X n j)) ≤ a n) : neutral F (Γ.lim X) := by
  choose l p b a t r using h
  have f : W.Fin X := ⟨has, fun n j x => p x n ▸ (((l x).lifts n j).fin_iff (has.1 n j).1 (has.1 n j).le_ambient_pow).2 (b x n j)⟩
  exact fun x => G.neutral_of_tendsto (Γ.to_lim has) f (.of_forall fun n => (congr((W n).ht $(p x n) (X n)).symm.trans (Stage.sum_congr _ ((l x).ht_eq f n))).trans_le (r x n)) (t x)

theorem Eval.lifted_const {B : I → L.Sub ι} {Y} (t : Λ.To B Y) (b : ∀ n, c.C (B n) ∧ On S (B n)) (s : S ⊆ W.sites) (d : Disjoint e.atlas.sites S)
    (lies : ∀ n j, (W n j).Lies Sᶜ) : e.lifted Λ G Y := by
  have co n j : (W n j).vars.Coef (B n) := ⟨(b n).1, On.mono (b n).2 (Set.subset_compl_comm.1 (lies n j).1)⟩
  have has := W.has_induced (X := fun n _ => B n) (fun n j => Vars.sh_of_coef (co n j)) fun n _ => On.mono (b n).2 s
  have ev (l : Lists W 𝒰) n j : l.ev n j (B n ⊓ (W n j).top ⊔ (W n j).bot) = B n ⊓ (l.pieces n).top j ⊔ (l.pieces n).bot j := by
    rw [l.ev_induced (Vars.moving_of_subsheaf (Vars.sh_of_coef (co n j))), Vars.ev_rat (Vars.rat_of_coef (co n j))]
  have y := neutral_of_lists G has fun x => by
    let l : Lists W 𝒰 := ⟨fun _ => x, x, fun _ => tendsto_const_nhds, _, fun _ _ => Vars.lifts ..⟩
    have a n j : Alike ((l.pieces n).lo j) ((l.pieces n).hi j) ((l.pieces n).bot j) (l.ev n j (B n ⊓ (W n j).top ⊔ (W n j).bot)) (rk (B n)) := by
      have o := l.in_on_of lies n j; have q := c.C.neutral (b n).1
      rw [ev, sup_comm]
      simpa [Pieces.bot, Pieces.top] using (adds_layer (isSubbundlePair_bot q.1) ((l.pieces n).subq j)
        (On.indep_compl ((On _).prod (Class.bot _) (b n).2) ((On _).prod o.1 o.2))).alike_right (Class.bot _) q
    refine ⟨l, fun _ => rfl, fun n j => (a n j).target.2, _, by simpa using t.tendsto_rk.mul (G.neutral.tendsto_defect x), fun n => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (l.h1_le n) (rk_nonneg _))
    simp only [Pieces.h1, Finset.mul_sum, mul_left_comm (rk (B n)), ← (a n _).h1_eq, add_zero]
    exact Pieces.sum_le _ fun j => le_h1 (a n j).target (a n j).target.1 le_rfl (a n j).target.3 _
  exact ⟨_, y, (e.to_emb Λ G (neutral_le y) (Γ.to_lim has)).unique (by simpa only [ev] using e.fits.outside t fun n => On.compl (b n).2 d)⟩

theorem Eval.lifted_mixed {J : I → Type} [∀ n, Fintype (J n)] {V : ∀ n, Pieces L (J n)} {A : Atlas L J} (fits : A.Fits 𝒰 c.Alg V)
    (a : A.AtlasInClasses c.C.toClass c.C.toClass) (v : ∀ n, (V n).StageInClass c.C.toClass) (z : ∀ n, (V n).shift = 0) (s : A.sites ⊆ W.sites) (d : Disjoint e.atlas.sites A.sites)
    (lies : ∀ n j, (W n j).Lies A.sitesᶜ) {X : ∀ n, (W n).J → J n → L.Sub Unit} (sh : ∀ n j i, (W n j).vars.SubsheafClass (X n j i))
    (on : ∀ n j i, On W.sites (X n j i)) (off : ∀ n j i, On A.auxᶜ (X n j i))
    (le : ∀ n j i, (W n j).lo ⊓ (V n).hi i ⊔ (W n j).hi ⊓ (V n).lo i ≤ X n j i ∧ X n j i ≤ (W n j).hi ⊓ (V n).hi i)
    (small : ∀ x, ∃ l : Lists W 𝒰, (∀ n, l.probe n = x) ∧ (∀ n j i, Bdl (l.ev n j (X n j i))) ∧ Tendsto (fun n => (W n).sum fun j =>
      (V n).h0 (fun i => l.ev n j (X n j i)) ((l.pieces n).hi j ⊓ (V n).hi ·) ((l.pieces n).shift j)) 𝒰 (𝓝 0))
    {Y} (t : Λ.To (fun n => (e.atlas.chart n).pull fun j => (A.chart n).pull fun i => e.ev n j (X n j i)) Y) : e.lifted Λ G Y := by
  obtain ⟨ε, zero, f⟩ := fits.fits
  choose D cD oD rD key using fun n => (f n).exists_absorb (a n) (v n) (fun _ _ _ => c.C.neutral) (z n)
  simp only [A.sites_eq, A.aux_eq] at oD key
  have co n j {ι} [Finite ι] {B : L.Sub ι} (b : c.C B) (o : On A.sites B) : (W n j).vars.Coef B := ⟨b, On.mono o (Set.subset_compl_comm.1 (lies n j).1)⟩
  have oV n : (V n).StageInClass (On A.sites) := (fits.on n).mono fun _ _ _ o => On.mono o Set.sdiff_subset
  have oA n := (A.chart n).in_on (A.sites_eq n).le
  have mem n {P : Class L} (p : ∀ {ι} [Finite ι] {B : L.Sub ι}, c.C B → On A.sites B → P B) : (A.chart n).ChartInClasses P P ∧ (V n).StageInClass P ∧ P (D n) ∧
      ∀ {Y Y' X}, P Y → P Y' → (∀ i, P (X i)) → P ((A.chart n).absorb (V n) (D n) Y Y' X) :=
    have h : (A.chart n).ChartInClasses P P := fun q => ⟨p (a n q).1 (oA n q).1, p (a n q).2.1 (oA n q).2.1, p (a n q).2.2 (oA n q).2.2⟩
    have k : (V n).StageInClass P := fun i => ⟨p (v n i).1 (oV n i).1, p (v n i).2 (oV n i).2⟩
    ⟨h, k, p (cD n) (oD n), fun y y' x => P.sup (P.inf (Chart.pull_mem _ h fun i => P.sup (x i) (k i).1) (P.inf y' (p (cD n) (oD n)))) y⟩
  let B n j := (A.chart n).absorb (V n) (D n) (W n j).lo (W n j).hi (X n j)
  have has : W.Has B := ⟨fun n j => ⟨(mem n fun b o => Vars.sh_of_coef (co n j b o)).2.2.2 (W n j).sh_lo (W n j).sh_hi (sh n j), (pow_unit _).trans_le le_sup_right,
    (sup_le (inf_le_right.trans inf_le_left) (W n j).lo_le_hi).trans (pow_unit _).ge⟩, fun n j => (mem n fun _ o => On.mono o s).2.2.2 (W.on_lo n j) (W.on_hi n j) (on n j)⟩
  have ev (l : Lists W 𝒰) n j : l.ev n j (B n j) = (A.chart n).absorb (V n) (D n) ((l.pieces n).lo j) ((l.pieces n).hi j) (fun i => l.ev n j (X n j i)) ∧
      ∀ i, On A.auxᶜ (l.ev n j (X n j i)) ∧ (l.pieces n).lo j ⊓ (V n).hi i ⊔ (l.pieces n).hi j ⊓ (V n).lo i ≤ l.ev n j (X n j i) ∧
        l.ev n j (X n j i) ≤ (l.pieces n).hi j ⊓ (V n).hi i := by
    obtain ⟨m₁, m₂, m₃, -⟩ := mem n fun b o => Vars.moving_of_subsheaf (Vars.sh_of_coef (co n j b o))
    obtain ⟨r₁, r₂, r₃, -⟩ := mem n fun b o => Vars.rat_of_coef (co n j b o)
    have x i := Vars.moving_of_subsheaf (sh n j i); have y := Vars.moving_of_subsheaf (W n j).sh_lo; have y' := Vars.moving_of_subsheaf (W n j).sh_hi
    have x' i : (W n j).vars.Mov ((X n j ⊔ (V n).lo) i) := Class.sup _ (x i) (m₂ i).1
    refine ⟨?_, fun i => ⟨(l.lifts n j).fits.on_ev (x i) ((lies n j).1.trans (by simpa [A.aux_eq, A.sites_eq] using (A.chart n).subset)) (off n j i), ?_, ?_⟩⟩
    · have q := Chart.pull_mem _ m₁ x'
      simp only [B, Chart.absorb]
      rw [PHom.map_sup _ (Class.inf _ q (Class.inf _ y' m₃)) y, PHom.map_inf _ q (Class.inf _ y' m₃), PHom.map_inf _ y' m₃, Vars.ev_rat r₃,
        Chart.map_pull _ _ m₁ x' (fun p => PHom.onMap_eq_self _ (m₁ p).1 (Vars.ev_rat (r₁ p).1)) fun p => Vars.ev_rat (r₁ p).2.1]
      simp only [Pi.sup_apply, PHom.map_sup _ (x _) (m₂ _).1, Vars.ev_rat (r₂ _).1]; rfl
    · simpa [y, y', m₂ i, Class.inf, Vars.ev_rat (r₂ i).1, Vars.ev_rat (r₂ i).2] using
        (l.ev n j).mono (Class.sup _ (Class.inf _ y (m₂ i).2) (Class.inf _ y' (m₂ i).1)) (x i) (le n j i).1
    · simpa [y', m₂ i, Vars.ev_rat (r₂ i).2] using (l.ev n j).mono (x i) (Class.inf _ y' (m₂ i).2) (le n j i).2
  choose l p b small using small
  have bdl (l' : Lists W 𝒰) n j i : Bdl (l'.ev n j (X n j i)) :=
    have u := ((le n j i).2.trans inf_le_left).trans ((W n j).subq 0).4
    ((l'.lifts n j).fin_iff (sh n j i) u).1 (p (l'.probe n) n ▸ (((l _).lifts n j).fin_iff (sh n j i) u).2 (b ..))
  replace key (l : Lists W 𝒰) n j := key n (X := fun i => l.ev n j (X n j i)) ((l.pieces n).shift j) ((l.pieces n).subq j) (l.in_on_of lies n j).1 (l.in_on_of lies n j).2
    (fun i => ⟨bdl l n j i, ((ev l n j).2 i).1⟩) fun i => ((ev l n j).2 i).2
  have ev' l n j := (ev l n j).1
  simp only [← ev'] at key
  have y := neutral_of_lists G has fun x => by
    refine ⟨l x, p x, fun n j => (ev (l x) n j).1 ▸ (mem n fun b _ => (c.C.neutral b).1).2.2.2 (Pieces.subq _ j).1 (Pieces.subq _ j).2 (b x n j), _,
      ((small x).add (zero.mul (fits.size.mul G.neutral.size))).add (G.neutral.tendsto_defect x) |>.trans_eq (by simp), fun n => ?_⟩
    have h := (l x).h1_le n
    rw [p] at h
    simp only [Pieces.ht, Pieces.bot, pow_unit]
    refine (((l x).pieces n).sum_le fun j => (key (l x) n j).2).trans (le_trans (le_of_eq ?_) (add_le_add_right h _))
    simp only [Stage.size, ← Stage.sum_const_mul, ← Stage.sum_add]
    refine .trans (Stage.sum_congr (W n) fun j => ?_) (Stage.sum_add ..)
    simp [Vars.moving_of_subsheaf (W n j).sh_lo, Vars.moving_of_subsheaf (W n j).sh_hi, Piece.size]
  have u := e.to_emb Λ G (neutral_le y) (Γ.to_lim has); have top := e.fits.top (Λ := Λ) (ι := Unit)
  have tD : Λ.To D ⊤ := Λ.to_top.congr_dist (squeeze_zero (by simp) (fun n => by simpa [dist_eq_excess_add_excess, excess_eq_zero₂.2] using rD n) zero)
  have o n : On (e.atlas.chart n).sitesᶜ (D n) := e.atlas.sites_eq n ▸ On.compl (oD n) d
  have o' n j : On (e.atlas.chart n).auxᶜ ((A.chart n).pull fun i => e.ev n j (X n j i)) := e.atlas.aux_eq n ▸ On.compl
    (Chart.pull_mem _ (mem n fun _ o => On.mono o s).1 fun i => (e.lifts n j).fits.on_ev (Vars.moving_of_subsheaf (sh n j i)) (W.subset n j) (on n j i)) e.off
  refine ⟨_, y, le_antisymm ?_ ?_⟩
  · exact le_trans (by simp) <| (tD.inf u.lim).le t fun n =>
      (Chart.inf_le_pull (o n) (u.off n)).trans (Chart.pull_mono _ fun j => (inf_comm ..).trans_le (key _ n j).1)
  refine le_trans (by simp) ((tD.inf (t.inf top.lim)).le u.lim fun n => ?_)
  rw [← Chart.pull_inf _ (o' n) (top.off n)]
  refine (Chart.inf_le_pull (o n) fun j => (On _).inf (o' n j) (top.off n j)).trans (Chart.pull_mono _ fun j => ?_)
  refine le_trans (le_sup_of_le_left fun v m => ?_) (ev _ n j).1.ge
  exact ⟨Chart.pull_mono _ le_sup_left m.2.1, (pow_unit _).le m.2.2, m.1⟩

end GaussianFoundations.Points.Isotropic
