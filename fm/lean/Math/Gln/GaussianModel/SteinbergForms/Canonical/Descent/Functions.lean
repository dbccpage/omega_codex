import Gln.GaussianModel.SteinbergForms.Canonical.Descent.RationalSections
import Gln.GaussianModel.SteinbergForms.Canonical.RationalFunctions

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Filling Cover.Lengths
open SteinbergRankThree (Bop)

variable {n : ℕ} {ι a b m : Type} [Fintype a] [Fintype b] [Fintype m] {C : ι → Chart n} {Q : Common C} {θ e e' η ξ : ℝ} {L R : Set Site} {u v w : Fin 2 → ℝ}

namespace Common
theorem NearMap.sum {f : m → ∀ p, (C p).Pt → (C p).K.Map a b} (h : ∀ j, Q.NearMap e (f j)) : Q.NearMap (Fintype.card m * e) fun p y => ∑ j, f j p y := by
  rw [Fintype.card]
  induction (Finset.univ : Finset m) using Finset.cons_induction with
  | empty => simpa using ofMat (Q := Q) (0 : Mat a b)
  | cons j s _ ih => exact ((h j).add ih).mono (by rw [Finset.card_cons]; push_cast; linarith) (by simp)

theorem NearMap.left {f : ∀ p, (C p).Pt → (C p).K.Map a b} (h : Q.NearMap e f) (m) [Fintype m] : Q.NearMap (Fintype.card m * e) fun p y => (f p y).left m := by
  classical
  have k (j : m) := (ofMat (Q := Q) (Mat.of fun (x : b → _) (i : b × m) => if i.2 = j then x i.1 else 0)).comp (h.comp (ofMat (Mat.pull fun i : a => (i, j))))
  refine (NearMap.sum k).mono (by simp) fun p y => congrArg Lin.Map.graph ?_
  ext; simp

theorem Mem.exists_basis {A : Family C a} (h : Q.Mem A) {U} (cU : U.Countable) (cR : R.Countable) (d : Disjoint R U) (o : ∀ p y, On U (A p y)) (pθ : 0 < θ) (pe : 0 < e)
    (r : ∀ p y, |rk (A p y) - (Nat.card a - 1)| ≤ e) : ∃ τ : Q.F.Map Unit a, Q.k τ.graph ∧ On Rᶜ τ.graph ∧ τ.act (ball 0) ≤ ball 0 ∧
      ∀ p, ((C p).mean fun y => len (ball 0) (((Q.emb p).onMap τ).act (ball 0) ⊔ ball θ ⊔ sub (A p y))) ≤ θ * (3 * e) := by
  obtain ⟨X, ⟨kX, rX⟩, k⟩ := h.near.exists_transverse pe pθ zero_le_one
  obtain ⟨S, cS, oX⟩ := GaussianFoundations.exists_on X
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint cU cS cR d
  replace oX := On.mono (On.image oX g) off.subset_compl_left
  obtain ⟨τ, -, kτ, -, oτ, -, -, -, i⟩ := (Q.ground.lat (Q.k.perm_mem g kX)).exists_basis Q.ground Unit (by simp [rX]) cR
  refine ⟨τ, kτ, oτ, i.trans_le (lat_le_ball _), fun p => le_of_eq_of_le ?_ ((k p).trans (by grw [(C p).mean.le_const (r p)]; linarith))⟩
  rw [show ((Q.emb p).onMap τ).act (ball 0) = lat (GaussianFoundations.perm g (Q.emb p X)) by simpa [mod_act] using congr(Q.mod p $i)]
  congr 1; funext y
  simpa [On.fixed (o p y) fix] using len_move g (ball 0) (lat (Q.emb p X) ⊔ ball θ ⊔ sub (A p y))

end Common

variable [n.AtLeastTwo]

abbrev rowAt {K : Lin} [Tensor K] [ValuedField K] {P : Type} (t : m → P → Bop K) (y : P) : K.Map m Unit := Bop.toMap (.of fun (_ : Unit) i => t i y)

theorem rowAt_apply [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {P : Type} (t : m → P → Bop K) (y x) : rowAt t y x = ∑ j, Bop.val (t j y) fun _ => x j := by
  ext; simp [Bop.toMap_apply]

theorem valueAt_row [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {P : Type} (t : m → P → Bop K) (y) : valueAt (.of fun _ : Unit => t) y = rowAt t y := rfl

theorem len_right_product {K : Lin} [Tensor K] [ValuedField K] {S : K.Mod a} {X : K.Sub b} {A} (i : S ≤ ball 0) (x : On L X) (o : Lies Lᶜ S) :
    len (S.right m ⊡ lat X) ((ball θ ⊔ sub (.right m A)).left b) = Nat.card m * len (S ⊡ lat X) ((ball θ ⊔ sub A).left b) := by
  have w := within_left (product_le_ball i (lat_le_ball X)) (le_sup_left : ball θ ≤ _ ⊔ sub A)
  rw [← len_right _ _ w, ← len_reindex (Equiv.prodAssoc m a b).symm _ _ (w.imp fun _ k => by rw [Lax.map_right]; exact right_mono k), product_lat, product_lat,
    Lax.map_right, ← ball_right θ, ← right_sup]
  generalize ball θ ⊔ sub A = J
  congr 1 <;> ext <;> simp [tens, forall_and, forall_comm (α := b)]

theorem rowAt_axis [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {P : Type} [DecidableEq m] (t : m → P → Bop K) (y j) : (rowAt t y).comp (.ofMat (axis j)) = Bop.val (t j y) := by
  ext; rw [Lin.Map.comp_apply, Bop.toMap_apply, Fintype.sum_eq_single j fun i h => by simp [axis, h, ← Pi.zero_def]]; simp [axis]

theorem act_rowAt [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {P : Type} (t : m → P → Bop K) (y) : (rowAt t y).act (ball 0) = values t y := by
  classical simp only [act_eq_sup (rowAt t y), rowAt_axis]; rfl

theorem on_rowAt [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {P : Type} {t : m → P → Bop K} {y} (o : ∀ j, (t j y).On L) : On L (rowAt t y).graph := by
  classical
  rw [← sum_axis (rowAt t y)]; simp only [rowAt_axis]
  exact Finset.sum_induction _ (On L).HasMap (fun _ _ => .add) .zero fun j _ => .comp (o j) (.ofMat _)

omit [n.AtLeastTwo] in
theorem near_rowAt {t : m → Tuple C} (h : ∀ j, Q.NearMap e fun p y => Bop.val (t j p y)) : Q.NearMap (Fintype.card m * e) fun p => rowAt (t · p) := by
  classical
  exact (Common.NearMap.sum fun j => (h j).comp (.ofMat (.pull fun _ => j))).mono (by simp) fun p y => congrArg _ (by
    let := (C p).datum; simpa only [rowAt_axis] using sum_axis (rowAt (t · p) y))

namespace Chart
variable (C : Chart n)

theorem size_eq (θ) (f : C.Fun) : C.size θ f = letI := C.datum; Canonical.size C.Y θ (Bop.val <| f ·) := by
  simp only [Canonical.size, clip, sup_idem]; rfl

theorem length_eq (θ) (f : Matrix a b C.Fun) : C.length θ f = letI := C.datum; Canonical.size C.Y θ (valueAt f) := by simp only [Canonical.size, clip, sup_idem]; rfl

def reach (θ : ℝ) (u v : Fin 2 → ℝ) (s : m → C.Fun) : ℝ := letI := C.datum
  len ((onFrames C.Y (C.weight u) (C.weight u + C.weight v) (.of fun _ : Unit => s)).act (ball 0)) (ball θ)

theorem reach_div (s : m → C.Fun) : C.reach θ u v s = letI := C.datum
    len ((Lin.Map.matrix fun (_ : Unit) j => C.Y.act (C.div u) (C.div (u + v)) (s j)).act (ball 0)) (ball θ) :=
  letI := C.datum; congrArg (fun x => len ((onFrames C.Y (C.weight u) x (.of fun _ : Unit => s)).act (ball 0)) (ball θ)) (C.weight.map_add u v).symm

theorem vol_eq (w) : C.vol w = letI := C.datum; rk (C.Y.frame (.std n (C.weight w))) := rfl

variable {C} in
theorem IsLine.exists_row [DecidableEq m] {N} {q c₀} {t f : Fin N → C.Fun} {B A} {π : C.Pt → C.K.Map a Unit} {τ} {g : C.K.Map m (a × Fin N)} {S} {μ ρ d : ℝ}
    (line : C.IsLine θ η w q c₀ t f B) (ev : ∀ y, Evaluates L θ e (π y) τ (A y) (Bop.val (q y)) (rowAt t y) (B y)) (pθ : 0 < θ) (pe : 0 < e) (rB : C.Reads B) (rA : C.Reads A)
    (few : C.HasFewSections (fun y => B y ⊔ (A y).pow _) (u + v) (μ * ρ) (μ * e)) (pρ : 0 ≤ ρ) (m₁ : Nat.card a * μ ≤ 1) (_ : 0 < μ) (pu : ∀ k, 0 < u k) (pw : 0 ≤ w) (pη : 0 ≤ η)
    (ηv : ∀ k, η ≤ v k) (ηe : η ≤ e) (iτ : τ.act (ball 0) ≤ ball 0) (oτ : On C.sitesᶜ τ.graph) (ig : g.act (ball 0) ≤ ball 0) (og : On C.sitesᶜ g.graph)
    (dπ : (C.mean fun y => dist (π y).graph (along τ ((A y).pow a))) ≤ e) (eξ : 21 * (θ + 1) * e ≤ ξ)
    (unit : θ * ρ - C.reach θ u w f + 7 * (θ + 1) * e * (2 * C.vol (u + w) + C.vol u) ≤ C.vol u * d) (iS : S ≤ ball 0) (oS : Lies C.sitesᶜ S)
    (eg : g.act (ball 0) = Lin.Sub.right a S) : ∃ c s : m → C.Fun, (∀ j, (C.IsForm u (c j) ∧ θ - d ≤ C.size θ (c j)) ∧ C.IsForm (w + u) (s j) ∧ ∀ h : C.Fun,
      (∀ y, Bop.val (h y) = ((π y).comp ((rows a (rowAt t y)).comp g)).comp (.ofMat (axis j))) → C.size θ (s j - q * h * c j) ≤ ξ) ∧
      ∀ x, Fintype.card a * C.span θ (x + u) (x + (w + u)) (fun y => B y ⊔ (A y).pow _) S ≤
        C.reach θ x (w + u) s + θ * Fintype.card m * (C.vol (x + u) - C.vol x) + C.vol (x + (w + u)) * (ξ + Fintype.card m * ξ + Fintype.card m * d) := by
  let := C.datum
  have r := rB.sup (Reads.pow (ι := Fin N) rA)
  rw [HasFewSections, div_eq, C.weight.map_add] at few
  replace few := (few.right a).mono (fun _ => le_rfl) (v' := ρ) (e' := e) (by nlinarith) (by nlinarith)
  rw [right_top] at few
  have hf : IsMat C.Y (C.weight w) (.of fun _ : Unit => f) := fun _ => line.form
  have hc := (isMat_diagonal (Y := C.Y) (v := C.weight fun _ => η) (c := fun _ : Fin N => c₀) fun _ => line.narrow.1).mono (C.weight_mono (b := v) ηv)
  have e₃ := line.unit; have e₄ := line.onto; have e₅ := line.near
  rw [size_eq] at e₃; rw [length_eq] at e₄ e₅
  grw [ηe] at e₃ e₄ e₅
  obtain ⟨c, s, form, big⟩ := Canonical.exists_row ev pθ pe (reads_right r a) few hf hc (fun k => mul_pos (C.scale_pos k) (pu _))
    (fun k => mul_nonneg (C.scale_pos k).le (pη.trans (ηv _))) (by simpa using C.weight_mono pw) iτ oτ ig og dπ (line.kernel.trans ηe) e₃ e₄ (e₅.trans_eq' (by
      congr 1; funext y; ext1; simp only [Lin.Map.sub_apply, Lin.Map.comp_apply, valueAt_diagonal, valueAt_row, rowAt_apply]; simp [Finset.sum_sub_distrib]))
  have vol {w z} (e : C.weight w = z) : C.vol w = rk (C.Y.frame (.std n z)) := by subst e; rfl
  rw [vol (C.weight.map_add u w)] at unit
  replace big := big d unit
  refine ⟨c, s, fun j => ⟨⟨(form j).1, (big.1 j).trans (C.size_eq ..).ge⟩, by rw [IsForm, div_eq, C.weight.map_add]; exact (form j).2.1, fun h e => ?_⟩, fun x => ?_⟩
  · have := (form j).2.2.trans eξ
    simp only [← e] at this; exact (C.size_eq ..).trans_le this
  have k := big.2 (C.weight x)
  have z := rk_nonneg (C.Y.frame (.std n (C.weight x + (C.weight w + C.weight u))))
  grw [eξ, show 7 * (θ + 1) * e ≤ ξ by linarith [mul_pos pθ pe], eg, len_right_product iS (on_germs ..) oS, Nat.card_eq_fintype_card] at k
  have e₁ {D E z z' A} (e : C.weight D = z) (e' : C.weight E = z') : C.span θ D E A S = len (S ⊡ lat (germs C.Y z z')) ((ball θ ⊔ sub (value C.Y A)).left _) := by subst e e'; rfl
  have e₂ {v z} (e : C.weight v = z) : C.reach θ x v s = len ((onFrames C.Y (C.weight x) (C.weight x + z) (.of fun _ : Unit => s)).act (ball 0)) (ball θ) := by subst e; rfl
  have sum : C.weight (x + (w + u)) = C.weight x + (C.weight w + C.weight u) := by simp only [C.weight.map_add]
  rw [e₁ (C.weight.map_add ..) sum, e₂ (C.weight.map_add ..), vol sum, vol (C.weight.map_add x u), r.value_eq]; exact k

end Chart

variable (Q) in
structure Common.IsSection (L : Set Site) (θ ξ d : ℝ) (u w : Fin 2 → ℝ) (q h c s : Tuple C) : Prop where
  near : Q.NearMap ξ fun p y => Bop.val (h p y)
  above : h.Above (-ξ)
  on (p y) : (h p y).On L
  denom (p) : (C p).IsForm u (c p) ∧ θ - d ≤ (C p).size θ (c p)
  num (p) : (C p).IsForm (w + u) (s p) ∧ (C p).size θ (s p - q p * h p * c p) ≤ ξ

set_option maxHeartbeats 600000 in
theorem Stem.exists_functions [Finite ι] [Nonempty ι] (T : Stem Q θ e') {N k : ℕ} {q : Tuple C} {t a : Fin N → Tuple C} {B : Family C (Fin N)} {S : Q.F.Mod (Fin N)}
    {ρ : ι → ℝ} {d} (line : ∀ p, ∃ c, (C p).IsLine θ η w (q p) c (t · p) (a · p) (B p)) (near : ∀ i, Q.NearMap η fun p y => Bop.val (t i p y)) (cL : L.Countable)
    (dL : Disjoint (allSites C ∪ T.U) L) (on : ∀ p y, On L (B p y) ∧ ∀ i, (t i p y).On L) (rB : ∀ p, (C p).Reads (B p)) (pu : ∀ k, 0 < u k) (pw : 0 ≤ w) (pη : 0 ≤ η)
    (ηv : ∀ k, η ≤ v k) (ηe : η ≤ e) (μ₇ : 7 * T.μ ≤ e) (e₁ : e ≤ 1) (eξ : 21 * (θ + 1) * e ≤ ξ ∧ 8 * N * e ≤ ξ)
    (few : ∀ p, (C p).HasFewSections (fun y => B p y ⊔ (T.A p y).pow _) (u + v) (T.μ * ρ p) (T.μ * e)) (pρ : 0 ≤ ρ)
    (unit : ∀ p, θ * ρ p - (C p).reach θ u w (a · p) + 7 * (θ + 1) * e * (2 * (C p).vol (u + w) + (C p).vol u) ≤ (C p).vol u * d)
    (sS : Cover.Rational.Spanned Q.k S) (iS : S ≤ ball 0) (oS : Lies (allSites C)ᶜ S) (rS : rk (span S) ≤ k * T.μ) :
    ∃ (V : Set Site) (h c s : Fin k → Tuple C), V.Countable ∧ Disjoint (allSites C) V ∧ (∀ j, Q.IsSection V θ ξ d u w q (h j) (c j) (s j)) ∧ ∀ p,
      (∀ I : _ → _, (∀ y, ball θ ≤ I y ∧ Lies L (I y)) → T.μ * (((C p).mean fun y => clip θ (values (h · p) y) (I y)) - ξ) ≤
        (C p).mean fun y => len ((rowAt (t · p) y).act (Q.mod p S)) (I y ⊔ sub (T.A p y))) ∧
      ∀ x, (1 - e) * (C p).span θ (x + u) (x + (w + u)) (fun y => B p y ⊔ (T.A p y).pow _) (Q.mod p S) ≤
        T.μ * ((C p).reach θ x (w + u) (s · p) + θ * k * ((C p).vol (x + u) - (C p).vol x) + (C p).vol (x + (w + u)) * (ξ + k * ξ + k * d)) := by
  obtain ⟨U, X, A, μ, _, off, bal, mA, _, rA⟩ := T
  let := (C (Classical.arbitrary ι)).datum
  dsimp only at *
  obtain ⟨pμ, pθ, -⟩ := (bal (Classical.arbitrary ι)).pos
  have μe : μ ≤ e := by linarith
  have cU := (bal (Classical.arbitrary ι)).countable; have cA := countable_allSites (C := C); have pe := pμ.trans_le μe; have oA p := (bal p).on
  have pθe := mul_pos pθ pe
  obtain ⟨m, m₀, m₁, m₂⟩ : ∃ m : ℕ, 1 ≤ m ∧ m * μ ≤ 1 ∧ 1 ≤ (m + 1) * μ := ⟨⌊1 / μ⌋₊, Nat.floor_pos.2 ((one_le_div pμ).2 (μe.trans e₁)),
    (le_div_iff₀ pμ).1 (Nat.floor_le (by positivity)), (div_le_iff₀ pμ).1 (Nat.lt_floor_add_one _).le⟩
  have rank p y : rk ((A p y).pow (Fin m)) = m - m * μ := by rw [← (bal p).exc_eq y, excess_of_ge₂ le_top]; simp; ring
  obtain ⟨τ, kτ, oτ, iτ, cok⟩ := (mA.pow (Fin m)).exists_basis cU (cA.union cL) (by sites) (by sites) pe pμ fun p y => by rw [rank]; simp; exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨W, sW, cW, oτ⟩ := On.exists_countable oτ
  obtain ⟨V, dV, cV, along⟩ := exists_along_on (a := Fin m) (b := Unit) (cU.union cW) (cA.union cL) (by sites)
  choose π oπ iπ dπ using fun p y => along ((Q.emb p).onMap τ) ((A p y).pow _) (on_onMap _ (On.inr oτ)) (by sites) e pe
  clear along
  replace dπ p : ((C p).mean fun y => dist (π p y).graph (along ((Q.emb p).onMap τ) ((A p y).pow _))) ≤ e := by
    have : Bdd fun y => len (ball 0) (((Q.emb p).onMap τ).act (ball 0) ⊔ ball e ⊔ sub ((A p y).pow (Fin m))) := bdd_len e
    simp only [rank] at dπ
    grw [(C p).mean.mono (dπ p), Weight.map_add, Weight.const_mul, cok p, mean_const]; simp; field_simp; linarith
  replace sS : Cover.Rational.Spanned Q.k (S.right (Fin m)) := let ⟨_, _, b, h, e⟩ := sS; ⟨_, inferInstance, b.right _, Class.HasMap.right h, by rw [← ball_right, act_right, e]⟩
  obtain ⟨g, -, kg, -, og, -, -, -, eg⟩ := sS.exists_basis Q.ground (Fin k)
    (by simp; grw [rS]; linear_combination (k : ℝ) * m₁) cA
  obtain ⟨G, sG, cG, og⟩ := On.exists_countable og
  have ig p := onMap_integral (Q.scales p) (φ := g) (by grw [eg, iS, ball_right])
  replace eg p : ((Q.emb p).onMap g).act (ball 0) = (Q.mod p S).right _ := by simpa [mod_act] using congr(Q.mod p $eg)
  choose c₀ line using line
  have ev p y : Evaluates L θ e (π p y) ((Q.emb p).onMap τ) (A p y) (Bop.val (q p y)) (rowAt (t · p) y) (B p y) :=
    ⟨⟨pθ, pe, e₁⟩, ⟨by sites, on_onMap _ (by sites), by sites, on_rowAt (on p y).2, (on p y).1⟩,
      ⟨iπ p y, onMap_integral (Q.scales p) iτ, ((line p).integral y).1, (act_rowAt ..).trans_le (Finset.sup_le fun i _ => ((line p).integral y).2 i)⟩, by simpa [(bal p).exc_eq]⟩
  have above j p y : (((π p y).comp ((rows _ (rowAt (t · p) y)).comp ((Q.emb p).onMap g))).comp (.ofMat (axis j))).act (ball 0) ≤ ball (-e) :=
    Finset.sup_le_iff.1 ((act_eq_sup _).ge.trans (by grw [act_comp, act_comp, ig, rows_le (ev p y).le.2.2.2, iπ])) j (Finset.mem_univ j)
  choose h eh using fun j p y => exists_bop_val_eq_of_act_ball_le (above j p y)
  have row p := (line p).exists_row (ev p) pθ pe (rB p) (rA p) (few p) (pρ p) (by simpa using m₁) pμ pu pw pη ηv ηe (onMap_integral (Q.scales p) iτ)
    (on_onMap _ (On.mono (show On (allSites C)ᶜ _ by sites) (Set.compl_subset_compl.2 (subset_allSites p)))) (ig p)
    (on_onMap _ (On.mono og (sG.trans (Set.compl_subset_compl.2 (subset_allSites p))))) (dπ p) eξ.1 (unit p) (by simpa using (Q.mod p).mono iS)
    ((Q.scales p).lies_mod.2 (Lies.mono oS (Set.compl_subset_compl.2 (subset_allSites p)))) (eg p)
  choose c s form big using row
  refine ⟨V ∪ L ∪ G, h, fun j p => c p j, fun j p => s p j, (cV.union cL).union cG, by sites, fun j => ⟨?_, fun p y => ?_, fun p y => ?_,
    fun p => (form p j).1, fun p => (form p j).2.imp_right (· _ (eh j p))⟩, fun p => ⟨fun I hI => ?_, fun x => ?_⟩⟩
  · have nπ : Q.NearMap _ π := ((Common.NearMap.const τ).along (mA.pow _).near).trans dπ
    have := (near_rowAt near).comp ((Common.NearMap.ofMat (Mat.pull fun i : Fin N => ((), i))).comp ((nπ.left (Fin N)).comp ((Common.NearMap.const g).comp (.ofMat (axis j)))))
    refine this.mono (by simp; grw [ηe]; linarith [eξ.2]) fun p y => congrArg Lin.Map.graph ?_
    dsimp only; rw [eh]; ext x
    simpa [rows] using congrFun (left_right (π p y) _ (ev p y).on.2.2.2.1 (ev p y).on.1 ((Q.emb p).onMap g ((axis j).app x))) ((), ())
  · grw [Bop.lattice, eh, above]; gcongr; linarith [eξ.1]
  · rw [Bop.On, eh]
    exact Class.HasMap.comp (.comp (On.inl (On.inl (oπ p y))) (.comp (.comp (.ofMat _) (.right (On.inl (On.inr (ev p y).on.2.2.2.1)))) (on_onMap _ (On.inr og)))) (.ofMat _)
  · have i : Q.mod p S ≤ ball 0 := by simpa using (Q.mod p).mono iS
    have b : Bdd fun y => len ((rowAt (t · p) y).act (Q.mod p S)) (I y ⊔ sub (A p y)) := bdd_len θ (fun y => by grw [i, (ev p y).le.2.2.2]) fun y => le_sup_of_le_left (hI y).1
    have z := (C p).mean.const_le (fun y => len_nonneg ((rowAt (t · p) y).act (Q.mod p S)) (I y ⊔ sub (A p y)))
    have l y : clip θ (values (h · p) y) (I y) ≤ _ := le_of_eq_of_le (by
      rw [clip_eq_len (M := values (h · p) y) (Finset.sup_le fun j _ => by grw [Bop.lattice, eh, above, e₁]) (hI y).1, ← eg, ← act_comp, ← act_comp, act_eq_sup]
      simp only [values, Bop.lattice, eh]; rfl) ((ev p y).inside i (hI y).1 (hI y).2)
    grw [(C p).mean.mono l, Weight.map_add, Weight.map_add, Weight.const_mul, Weight.const_mul, mean_const, dπ, ← eξ.1, Nat.card_fin]
    nlinarith [mul_pos pμ pe, mul_pos pμ pθe]
  · have k := big p x
    rw [Fintype.card_fin, Fintype.card_fin] at k
    grw [← k, ← mul_assoc]; gcongr; exacts [len_nonneg .., by linarith]

end SteinbergForms.Canonical
