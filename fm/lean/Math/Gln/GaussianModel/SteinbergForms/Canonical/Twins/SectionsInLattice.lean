import Gln.GaussianModel.SteinbergForms.Canonical.Twins.WideLines

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology
open Cover.Lengths (Reads value)
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (toMap)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {ι α : Type} [Fintype ι] [Finite α]
  {U : Set Site} {θ η δ ε e l : ℝ} {u v w z : Width} {σ : Scales} {N : ℕ} {f q : Y.Pt → Bop K}
set_option linter.unusedSectionVars false

variable (X) in
def _root_.SteinbergForms.Canonical.Target.Tells (A : Y.Pt → K.Sub α) : Prop := ∀ θ ≥ 1, ∀ ε > 0, ∃ (κ : Type) (_ : Finite κ) (G : Y.Pt → K.Sub (α ⊕ κ)), X.IsFun G ∧
  (Y.gauss.mean fun y => gap θ ((ball θ ⊔ sub (G y)).comap .inl) (sub (A y))) ≤ ε

variable (X) in
structure Solved (U : Set Site) (θ ε : ℝ) (I : Y.Pt → K.Mod ι) : Prop where
  lies (y) : Lies U (I y) ∧ ball θ ≤ I y
  near : ∃ (κ : Type) (_ : Finite κ) (f : Mat ι κ) (G : _), X.IsFun G ∧ (Y.gauss.mean fun y => gap θ ((ball θ ⊔ sub (G y)).comap f) (I y)) ≤ θ * ε

theorem Solved.mono {I : _ → K.Mod ι} {V} (h : Solved X U θ ε I) (l : U ⊆ V) : Solved X V θ ε I := ⟨fun y => (h.lies y).imp_left (Lies.mono · l), h.near⟩

theorem Solved.exists_off {I : _ → K.Mod ι} {S : Set Site} (h : Solved X U θ ε I) (s : S.Countable) (u : U.Countable) (d : Disjoint S U) (p : 0 < θ) (z : 0 < ε) :
    ∃ (κ : Type) (_ : Finite κ) (f : Mat ι κ) (G V : _), Set.Countable V ∧ Disjoint S V ∧ U ⊆ V ∧ X.IsFun G ∧ (∀ y, On V (G y)) ∧
      (Y.gauss.mean fun y => gap θ ((ball θ ⊔ sub (G y)).comap f) (I y)) ≤ 2 * θ * ε := by
  obtain ⟨κ, _, f, G, k, near⟩ := h.near
  obtain ⟨β, _, T, χ, R, m, l⟩ := k θ p ε z
  obtain ⟨V, v, r⟩ := exists_on R
  have c := v.union (Set.countable_iUnion fun k => (T k).countable)
  obtain ⟨g, fix, k⟩ := exists_perm_disjoint u c s d
  refine ⟨κ, ‹_›, f, fun y => perm g (R.relImage (Stalk.block T χ (X.pt y))), _, u.union (c.image g), d.union_right k, by simp,
    fun θ _ ε z => ⟨β, ‹_›, fun k => (T k).move g, χ, perm g R, fun k => X.move (m k) g, ?_⟩, fun y => On.inr (On.image (Class.relImage _ (On.inl r)
      (On.inr (Class.pi _ fun k => On.mono ((T k).on_K ..) (Set.subset_iUnion (fun k => (T k).sites) k)))) g), ?_⟩
  · have e (C : K.Sub κ) : distMod θ C C = 0 := by simp [distMod, excMod, len_of_le (le_sup_of_le_left (lat_le_sub C))]
    simp [Stalk.block, e, z.le]
  refine (Y.gauss.mean.mono (g := fun y => gap θ (sub (R.relImage (Stalk.block T χ (X.pt y)))) (sub (G y)) + gap θ ((ball θ ⊔ sub (G y)).comap f) (I y))
    fun y => ?_).trans (by rw [Weight.map_add]; simp only [gap_sub p, Weight.const_mul]; linear_combination near + θ * l)
  dsimp only; generalize R.relImage _ = C
  rw [show (ball θ ⊔ sub (perm g C)).comap f = move g ((ball θ ⊔ sub C).comap f) by simp, gap]
  nth_rw 1 2 [← Lies.fixed (h.lies y).1 fix]
  grw [dep_move, dep_move, ← gap, gap_triangle p.le _ ((ball θ ⊔ sub (G y)).comap f), gap_comap f le_sup_left le_sup_left, (gap_ball p.le).1, (gap_ball p.le).2]

theorem Wide.congruence (W : Wide X σ.div) (packs : X.Packs σ.div) (p : X.Pack v (σ.div v)) {κ} [Finite κ] {I A} (a : X.IsFun A) (o : ∀ y, On U (A y))
    (f : Mat ι κ) (h : (fun y => (ball θ ⊔ sub (A y)).comap f) = I) (u : U.Countable)
    (d : Disjoint p.R.sites U) (one : 1 ≤ θ) (z : 0 < ε) : ∃ E, ∀ᶠ ψ in X.G.thin, ∀ {H N M}, Weighs Y H N → (∀ y, Lies U (H y)) → M ≤ ball 0 →
      Lies (p.R.sites ∪ U) M → (wide ι ((Y.gauss.jet _ E).comp p.φ)).act M ≤ N.left _ → (Y.gauss.mean fun y => dep θ M (I y ⊔ (sub (p.Z ψ y)).pow ι)) ≤
        p.R.unit * ψ.area * ((Y.gauss.mean fun y => dep θ (H y) (I y)) + θ * ε) := by
  subst h
  have deep y : ball θ ≤ (ball θ ⊔ sub (A y)).comap f := (ball_le_comap f θ).trans (comap_mono _ le_sup_left)
  refine (W.transfer packs p a (by simp; positivity) u d o one z).imp fun E k => k.mono fun ψ k H N M h oH i m l => ?_
  have θ₀ : 0 ≤ θ := by positivity
  have map {M : K.Mod ι} (i : M ≤ ball 0) (N) : dep θ (M.map f) N = len M ((ball θ ⊔ N).comap f) := by rw [dep_eq (map_le_ball f i), len_map _ _ _]
  refine le_trans (Y.gauss.mean.mono fun y => ?_) ((k ((h.inf (.ball 0)).map f) (by sites) (map_le_ball f i) (by sites) ?_).trans_eq ?_)
  · have oZ : On p.R.sites (p.Z ψ y) := (Scales.reader p 0).on_Z ψ y
    have x := dep_pad (M := (ball 0 : K.Mod ι).map f) (A := A y) θ₀ oZ
    have z := dep_sup_pow (M := ball 0) (N := (ball θ ⊔ sub (A y)).comap f) θ₀ oZ
    rw [map le_rfl, map le_rfl] at x
    rw [dep_eq le_rfl, dep_eq le_rfl, sup_eq_right.2 (deep y), ← x] at z
    rw [map i, dep_eq i]
    refine (len_le_add_lost (J' := (ball θ ⊔ sub (A y ⊔ (p.Z ψ y).pow κ)).comap f) i ?_).trans_eq (by rw [z, sub_self, add_zero])
    rw [← sup_assoc, sup_eq_right.2 (deep y)]
    exact sup_le (by gcongr; simp) ((pow_le_comap _ _).trans (comap_mono f (le_sup_of_le_right (by simp))))
  · have e : (wide κ ((Y.gauss.jet _ E).comp p.φ)).comp (.ofMat f) = ((Lin.Map.ofMat f).left _).comp (wide ι ((Y.gauss.jet _ E).comp p.φ)) := by
      ext x ⟨k, j⟩; simpa using congrFun (wide_app ((Y.gauss.jet _ E).comp p.φ) f x j) k
    rw [← act_ofMat, ← act_ofMat, ← ValuedField.act_left, ← act_comp, e, act_comp, left_inf, ball_left]
    exact act_mono _ (le_inf l (Reader.jet_le_ball ⟨p, E, (act_mono _ (lat_le_ball _)).trans (σ.jet_ball ..)⟩ i))
  · congr 3; ext y; rw [map inf_le_right, dep, sup_eq_right.2 (deep y)]

theorem Wide.inside (W : Wide X σ.div) (packs : X.Packs σ.div) (p : X.Pack v (σ.div v)) {I} (h : Solved X U θ (ε / 8) I) (u : U.Countable)
    (d : Disjoint p.R.sites U) (one : 1 ≤ θ) (z : 0 < ε) : ∃ E, ∀ᶠ ψ in X.G.thin, ∀ {H N M}, Weighs Y H N → (∀ y, Lies U (H y)) → M ≤ ball 0 →
      Lies (p.R.sites ∪ U) M → (wide ι ((Y.gauss.jet _ E).comp p.φ)).act M ≤ N.left _ → (Y.gauss.mean fun y => dep θ M (I y ⊔ (sub (p.Z ψ y)).pow ι)) ≤
        p.R.unit * ψ.area * ((Y.gauss.mean fun y => dep θ (H y) (I y)) + θ * ε) := by
  have θ₀ : 0 < θ := by positivity
  obtain ⟨κ, _, f, G, V, c, dV, le, a, o, near⟩ := h.exists_off p.R.countable u d θ₀ (by positivity)
  refine (W.congruence packs p a o f rfl c dV one (half_pos z)).imp fun E k => (k.and (X.thin_fits p.mem)).mono fun ψ ⟨k, fit⟩ H N M b oH i m l => ?_
  have x := k b (fun y => Lies.mono (oH y) le) i (by sites) l
  have oZ y : On p.R.sites (p.Z ψ y) := (Scales.reader p 0).on_Z ψ y
  have eZ y : exc ⊤ (p.Z ψ y) = p.R.unit * ψ.area := (Scales.reader p 0).excess_top_Z_eq_unit_mul_area fit y
  have y := Y.gauss.mean.mono fun y => dep_sup_pow_le (N' := (ball θ ⊔ sub (G y)).comap f) θ₀.le (oZ y) M (Lies.compl (h.lies y).1 d)
  have t := Y.gauss.mean.mono fun y => dep_triangle θ₀.le (H y) (I y) ((ball θ ⊔ sub (G y)).comap f)
  simp (disch := fun_prop) only [gap, eZ, Weight.map_add, Weight.const_mul] at x y t near
  have := p.R.unit_pos; have := ψ.area_nonneg
  linear_combination x + y + p.R.unit * ψ.area * (t + near + θ / 4 * z.le)

theorem reads_val (h : (σ.chart Y).IsForm v f) : Reads Y (fun y => (Bop.val (f y)).graph) (Bop.val (Y.gauss.value f)).graph := by
  have e (a : Matrix Unit Unit (Bop K)) : toMap a = Bop.val (a () ()) := by ext; simp [Bop.toMap_apply]
  simpa [e] using (valued (a := .of fun _ _ : Unit => f) fun _ _ => h).graph

theorem on_val (h : (σ.chart Y).IsForm v f) (o : ∀ y, (f y).On U) : On (Y.sites ∪ U) (Bop.val (Y.gauss.value f)).graph :=
  (FilledFibreForms.Rep.jets Y.gauss 0).on (a := ⟨f, ⟨_, h.1.mem⟩, h.2⟩) o

theorem colength_mono (p : 0 ≤ θ) (l : v ≤ w) (E) (P : K.Mod _) : letI c v := dep θ ((Y.gauss.jet _ E).act (lat (Y.frame (σ.div v)))) P
    c v ≤ c w ∧ c w + θ * rk (Y.frame (σ.div v)) ≤ c v + θ * rk (Y.frame (σ.div w)) := by
  have i : (Y.act (σ.div v) (σ.div w) 1).act (lat (Y.frame _)) ≤ lat (Y.frame _) :=
    (act_mono _ (lat_le_ball _)).trans (act_one_le fun k => mul_le_mul_of_nonneg_left (l _) (σ.pos k).le)
  have j := i.trans (lat_le_ball _)
  have x := σ.dep_jet (Y := Y) (ι := Unit) (θ := θ) l le_rfl
  have y := dep_split (θ := θ) i j ⊥
  have bot {m} [Finite m] (M : K.Mod m) : dep θ (M.right Unit) ⊥ = dep θ M ⊥ := by simpa using dep_right (θ := θ) (κ := Unit) M ⊥
  simp only [act_right, bot] at x
  simp only [← Y.gauss.jet_one (σ.div_mono l), act_comp] at x ⊢
  grw [dep_act (σ.jet_ball ..) j, ← bot_le (a := Lin.Map.submodulePreimage ..)] at x
  rw [dep_eq (lat_le_ball _) ⊥, sup_bot_eq, len_lat_ball _ p] at x y
  refine ⟨by gcongr, ?_⟩
  grw [dep_act (σ.jet_ball ..) j, dep_act (σ.jet_ball ..) (lat_le_ball _), dep_triangle p (lat _) ((Y.act (σ.div v) (σ.div w) 1).act (lat (Y.frame _)))]
  rw [sup_bot_eq] at y; linarith

theorem of_holds {I} (h : (σ.chart Y).Holds θ e l w q I) (p : 0 ≤ θ) (le : w ≤ z) : ∃ H N U, Set.Countable U ∧ Disjoint Y.sites U ∧ Weighs Y H N ∧
    (∀ y, Lies U (H y)) ∧ Lies (Y.sites ∪ U) N ∧ (Y.gauss.mean fun y => dep θ (H y) ((Bop.val (q y)).act (ball 0 ⊓ I y))) ≤ e * θ ∧
    ∀ E, dep θ (lat (Y.frame (σ.div z))) ((Y.gauss.jet _ E).submodulePreimage ((ball θ ⊔ N).pow _)) ≤ θ * rk (Y.frame (σ.div z)) - l := by
  obtain ⟨A, U, c, d, o, r, near, long⟩ | ⟨m, s, r, u, v, v', -, big, fs, fr, near, long⟩ := h
  · refine ⟨_, _, U, c, d, r.weighs, fun y => lies_sub.2 (o y), lies_sub.2 (r.on c o), near, fun E => ?_⟩
    have x : dep θ (lat (Y.frame (σ.div w))) ((Y.gauss.jet _ E).submodulePreimage ((ball θ ⊔ sub (value Y A)).pow _)) ≤ θ * rk (Y.frame (σ.div w)) - l :=
      (dep_eq (lat_le_ball _) _).trans_le (long E)
    have y := (colength_mono (Y := Y) (σ := σ) p le E ((sub (value Y A)).pow _)).2
    simp only [dep_act (σ.jet_ball ..) (lat_le_ball _), pow_sup, ball_pow] at x y ⊢; linarith
  obtain ⟨S, cS, dS, os⟩ := exists_sites fs
  obtain ⟨R, cR, dR, or⟩ := exists_sites fun _ : Unit => fr
  replace os j y : (s j y).On (S ∪ R) := On.inl (os j y)
  replace or y : (r y).On (S ∪ R) := On.inr (or () y)
  have lies {U} {s : Fin m → K.Map Unit Unit} {r : K.Map Unit Unit} (a : ∀ j, On U (s j).graph) (b : On U r.graph) :
      Lies U (Finset.univ.sup fun j => (s j).act (ball 0 ⊓ r.submodulePreimage (ball θ))) := by simp only [act_eq_relImage, preact_eq_relPreimage]; sites
  refine ⟨_, _, _, cS.union cR, dS.union_right dR, .finsetSup (fun j => ((Weighs.ball 0).inf ((Weighs.ball θ).weighs_preact (reads_val fr))).act (reads_val (fs j))) .univ,
    fun y => lies (os · y) (or y), lies (fun j => on_val (fs j) (os j)) (on_val fr or), by simp only [dep, sup_comm (ball θ)]; exact near, fun E => ?_⟩
  generalize hN : Finset.univ.sup (fun j => (Bop.val (Y.gauss.value (s j))).act _) = N
  have key {v f} (h : (σ.chart Y).IsForm v f) (x j) : (fun _ => sub.onMap (Y.gauss.jet _ E) (sub.onMap (Y.act (σ.div u) (σ.div (u + v)) f) x) j) =
      sub.onMap (Bop.val (Y.gauss.value f)) fun _ => sub.onMap (Y.gauss.jet _ E) x j := by
    have e : (Lin.Map.ofMat (.pull fun _ : Unit => j)).comp ((Y.gauss.jet _ E).comp (Y.act (σ.div u) (σ.div (u + v)) f)) =
        (Bop.val (Y.gauss.value f)).comp ((Lin.Map.ofMat (.pull fun _ => j)).comp (Y.gauss.jet _ E)) := by
      rw [Y.gauss.jet_act E (acts h rfl).1 h.2]; ext; simp [diag_apply]
    simpa using congr(sub.onMap $e x)
  have i : (Finset.univ.sup fun j => (Y.act (σ.div u) (σ.div (u + v)) (s j)).act (ball 0 ⊓ (Y.act (σ.div u) (σ.div (u + v')) r).submodulePreimage (ball θ))) ≤
      lat (Y.frame _) ⊓ (Y.gauss.jet _ E).submodulePreimage (ball θ ⊔ N.pow _) := Finset.sup_le fun j _ =>
    le_inf ((act_mono _ inf_le_left).trans (act_le (fs j) rfl)) <| act_le_iff.2 fun x ⟨a, b⟩ => (mem_preact _).2 <| (mem_preact _).2 <| mem_right_sup <|
      mem_pow.2 fun k => by
        rw [key (fs j), ← hN]
        refine Finset.le_sup (f := fun j => (Bop.val (Y.gauss.value (s j))).act _) (Finset.mem_univ j) ((mem_act _).2 ⟨_, ⟨?_, (mem_preact _).2 ?_⟩, rfl⟩)
        · exact mem_ball_iff.1 (σ.jet_ball _ _ ((mem_act _).2 ⟨_, a, rfl⟩)) k
        · rw [← key fr]; exact mem_ball_iff.1 (act_ball_le (σ.jet_ball _ _) θ ((mem_act _).2 ⟨_, (mem_preact _).1 b, rfl⟩)) k
  change l + θ * (rk (Y.frame (σ.div (u + v))) - rk (Y.frame (σ.div w))) ≤ len (Finset.univ.sup fun j =>
    (Y.act (σ.div u) (σ.div (u + v)) (s j)).act (ball 0 ⊓ (Y.act (σ.div u) (σ.div (u + v')) r).submodulePreimage (ball θ))) (ball θ) at long
  have x := len_split ((Y.gauss.jet _ E).submodulePreimage (ball θ ⊔ N.pow _)) (inf_le_left : lat (Y.frame (σ.div (u + v))) ⊓ ball θ ≤ _)
  have deep := act_le_iff.1 (le_sup_of_le_left (b := N.pow _) (act_ball_le (σ.jet_ball (Y := Y) (u + v) E) θ))
  rw [len_inf, len_lat_ball _ p, sup_eq_right.2 (inf_le_of_right_le deep), inf_comm _ (ball θ), len_inf_of_le inf_le_left] at x
  have y := (colength_mono (Y := Y) (σ := σ) p big E (N.pow _)).1
  have z := (colength_mono (Y := Y) (σ := σ) p le E (N.pow _)).2
  simp only [dep_act (σ.jet_ball ..) (lat_le_ball _), pow_sup, ball_pow] at y z ⊢
  rw [dep_eq (lat_le_ball (Y.frame (σ.div (u + v)))), sup_eq_right.2 deep] at y
  linarith [len_mono_left i (ball θ) (inf_le_left.trans_within (lat_within_ball ..))]

theorem exists_solution (W : Wide X σ.div) (packs : X.Packs σ.div) {c t a I} {B : Y.Pt → K.Sub (Fin N)} (h : (σ.chart Y).IsLine θ η w q c t a B)
    (line : X.IsLine w η B) (g : (σ.chart Y).Generates θ δ δ w a) (holds : (σ.chart Y).Holds θ (e / 4) l w q I) (fam : Fam Y U B) (u : U.Countable)
    (d : Disjoint Y.sites U) (solved : Solved X U θ (e / 4 / 8) fun y => (rowAt t y).submodulePreimage (ball θ ⊔ I y)) (one : 1 ≤ θ) (w₀ : w.Pos) (η₀ : 0 < η)
    (ηδ : η ≤ δ) (δε : 2 * δ ≤ ε) (δe : δ ≤ e / 4) : ∃ (V A : _) (_ : Line X V A (w + fun _ => 2 * η) (1 + η) η) (p : X.Pack (fun _ => 2 * δ) (σ.div fun _ => 2 * δ)),
      Disjoint p.R.sites V ∧ U ⊆ V ∧ B ≤ A ∧ θ * σ.unit Y * (X.G.vol (w + fun _ => δ) - δ - 4 * η * X.G.vol (w + fun _ => ε)) ≤
        probe Y (σ.div (w + fun _ => ε)) θ A (ball 0) (lat (Y.frame (σ.div fun _ => ε))) ∧ ∃ M ≤ ball 0, Lies (p.R.sites ∪ V) M ∧
        rk p.Q * (l - θ * σ.unit Y * (δ + 4 * η * X.G.vol (w + fun _ => ε))) ≤ (Scales.reader p (w + fun _ => ε)).length θ A M ∧ ∀ᶠ ψ in X.G.thin,
          (Y.gauss.mean fun y => dep θ M ((rowAt t y).submodulePreimage (ball θ ⊔ I y) ⊔ (sub (p.Z ψ y)).pow _)) ≤ e * θ * (p.R.unit * ψ.area) := by
  have θ₀ : 0 < θ := by positivity
  have δ₀ := η₀.trans_le ηδ
  have ε₀ : 0 < ε := by linarith
  obtain ⟨H, J, S, cS, dS, weighs, oH, oJ, near, long⟩ := of_holds (z := w + fun _ => δ) holds θ₀.le fun _ => by simp [δ₀.le]
  obtain ⟨Ua, ca, da, oa⟩ := exists_sites h.form
  obtain ⟨Uc, cc, dc, oc⟩ := exists_sites fun _ : Unit => h.narrow.1
  obtain ⟨V, A, ℓ, dV, le, BA, close⟩ := line.exists_line fam.inl (u.union (cS.union (ca.union cc))) Y.countable (by sites) le_rfl η₀
  simp only [Set.union_subset_iff] at le
  have row := row h g one w₀ δ₀ ℓ.fam ℓ.countable (fun i y => (oa i y).mono le.2.2.1) (fun y => (oc () y).mono le.2.2.2) close X
  obtain ⟨p, off⟩ := packs (fun _ => 2 * δ) (fun _ => by positivity) _ ℓ.countable
  have dp : Disjoint p.R.sites V := p.sites_eq ▸ dV.union_left off.symm
  obtain ⟨E, inside⟩ := W.inside packs p (solved.mono le.1) ℓ.countable dp one (δ₀.trans_le δe)
  obtain ⟨M, i, oM, jets, len⟩ := row.exists_module (z' := w + fun _ => ε) p off θ₀ (fun _ => by simp; linarith) (fun _ => by simp; linarith) E
    (Lies.mono oJ (Set.union_subset_union_right _ le.2.1))
  refine ⟨V, A, ℓ, p, dp, le.1, BA, ?_, M, i, oM, le_trans (mul_le_mul_of_nonneg_left ?_ (rk_nonneg _)) len, inside.mono fun ψ k => ?_⟩
  · refine le_trans ?_ (row.le_testValue packs dV θ₀ (fun _ => ε₀) (fun _ => by simp; linarith) fun _ => by simp; linarith)
    rw [σ.rk_frame X (w := w + _) fun i => add_pos (w₀ i) ε₀]; linarith
  · grw [long, σ.rk_frame X (w := w + _) fun i => add_pos (w₀ i) δ₀, σ.rk_frame X (w := w + _) fun i => add_pos (w₀ i) ε₀]; linarith
  refine (k (((Weighs.ball 0).inf (((Weighs.ball θ).sup weighs).weighs_preact (valued row.form).graph)).act (valued row.narrow).graph) (fun y =>
    Lies.act (Class.inf _ (by simp) (Lies.lies_submodulePreimage (Class.sup _ (by simp) (Lies.mono (oH y) le.2.1)) (FilledFibreForms.on_toMap (row.on_a · · y))))
      (FilledFibreForms.on_toMap (row.on_c · · y))) i oM jets).trans ?_
  have := p.R.unit_pos; have := ψ.area_nonneg
  linear_combination p.R.unit * ψ.area * (mean_values h θ₀.le H I + near + 2 * η * one + 2 * θ * (ηδ + δe))

end SteinbergForms.Canonical.PairedFactors
