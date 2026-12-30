import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.RationalFormLift

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep deep_iff)
open Filling.Divisor (std)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)
open Model.Const (Rep Above Nearly constant)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {V : ValuedPow 𝒰 1 K}
  {sc : SteinbergRankThree.Limit.Scaled V} {L : (constant Y sc).Limit} {σ : Scales} {Q : Common fun _ : Unit => σ.chart Y} {N : Nearly Y} {C k₀ : SubField K} {k : SubField V.K}
  {S U : Set Site} {θ ε τ c : ℝ} {W A : Type} {s t : A → W} {u : W → Width} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem exists_scaled {f D} (p : 0 ≤ τ) (h : f ∈ Model.Const.ring L N ∧ L.Integral D f ∧ Off (Y.sites ∪ S) f) :
    ∃ g, (g ∈ Model.Const.ring L N ∧ Above L.toFibre τ g ∧ L.Integral D g ∧ Off (Y.sites ∪ S) g) ∧
      Bop.val (L.gauss.value g) = (scalarMap τ).comp (Bop.val (L.gauss.value f)) := by
  have i : L.Integral 0 fun _ => (Bop.power V.K τ).1 := .const (by simpa [Deep] using (Deep.power (K := V.K) τ).mono p)
  have o S : (Bop.power V.K τ).1.On S := by simp [Bop.On]
  exact ⟨_, ⟨mul_mem (Model.Const.const_mem (Goes.power sc τ) fun _ => N.power _) h.1, .mul (.pw τ) (h.2.1.above Model.Const.height_limit),
    i.mul h.2.1 (zero_add _), .mul (fun _ => o _) h.2.2⟩, by
    rw [L.gauss.value_mul i.mem h.2.1.mem (fun _ => o _) (h.2.2.mono (Model.Const.sites_constant.trans_subset le_sup_left)), L.gauss.value_const (o _)]; rfl⟩

variable (L N U s t u) in
structure Diagram (dim : Filling.Divisor n → ℕ) (e : Y.dim = dim) (π : ∀ i, V.K.Map (Fin (dim (std n (u i)))) (Fin (dim (std n (u i)))))
    (F : ∀ a, V.K.Map (Fin (dim (std n (u (s a))))) (Fin (dim (std n (u (t a)))))) where
  jet (v E : Width) : V.K.Map (Fin (dim (std n v))) (Fin (dim (std n E)))
  f : A → L.Pt → Bop V.K
  pos (i) : (u i).Pos
  tends_one (i) : Filling.Tends V (fun _ => (e ▸ Y.act (std n (u i)) (std n (u i)) 1 : K.Map (Fin (dim _)) (Fin (dim _)))) (π i)
  tends_jet (v E) : Filling.Tends V (fun _ => (e ▸ Y.gauss.jet (std n v) (std n E) : K.Map (Fin (dim _)) (Fin (dim _)))) (jet v E)
  form (a) : f a ∈ Model.Const.ring L N ∧ L.Integral (std n (u (t a)) - std n (u (s a))) (f a) ∧ Off (Y.sites ∪ ∅) (f a)
  act_le (a) : (F a).act (ball 0) ≤ ball 0
  one_comp (a) : (π (t a)).comp (F a) = F a
  jet_act (a E) : (jet _ E).comp (F a) = (diag _ (Bop.val (L.gauss.value (f a)))).comp (jet _ E)
  generates (i) {v : Width} : v.Pos → ∃ (α : Type) (_ : Fintype α) (g : α → _), (∀ j, g j ∈ Model.Const.ring L N ∧ L.Integral (std n (u i)) (g j) ∧ Off (Y.sites ∪ U) (g j)) ∧
    ∀ E, (jet (u i) E).act (ball 0) ≤ Finset.univ.sup fun j => (diag _ (Bop.val (L.gauss.value (g j)))).act ((jet v E).act (ball 0))

theorem twist_le_row {J : K.Map ι κ} {α β} [Fintype α] [Fintype β] {I : K.Map β κ} {a b : α → Bop K}
    (l : J.act (ball 0) ≤ Finset.univ.sup fun j => (diag _ (Bop.val (a j))).act (I.act (ball 0))) (e : ∀ j, Bop.val (b j) = (scalarMap τ).comp (Bop.val (a j))) :
    twist τ (((Lin.Map.ofMat (.pull Prod.snd)).comp J).act (ball 0)) ≤ (((rowOf b).left κ).comp (I.right α)).act (ball 0) := by
  classical
  grw [act_comp, l, ← act_twist, ← act_scalarMap, act_le_iff, act_le_iff, Finset.sup_le_iff]
  intro j _
  simp only [← act_le_iff, ← act_comp]
  refine le_trans (le_of_eq ?_) (act_mono _ (mat_le (.of fun x p => if p.1 = j then x p.2 else 0)))
  rw [← act_comp]; congr 1; ext x p
  simp [rowOf, e, diag_apply, ← congrFun (scalar_apply _ p.2) ()]
  rw [Finset.sum_eq_single j] <;> simp +contextual

theorem dep_le_deeper {M N : K.Mod ι} (i : M ≤ ball 0) (l : τ ≤ θ) : len M (N ⊔ ball τ) ≤ dep θ M N := by
  rw [dep_eq i, sup_comm]; gcongr

variable (k U) in
structure IsBasis (π : V.K.Map κ κ) (ψ : V.K.Map ι κ) : Prop where
  on : On Uᶜ ψ.graph
  le : ψ.act (ball 0) ≤ ball 0
  out : ∃ b : V.K.Map ι ι, (k b.graph ∧ On Uᶜ b.graph ∧ b.act (ball 0) ≤ ball 0) ∧ rk b.range ≤ rk π.range ∧ π.act (ball 0) ≤ (ψ.comp b).act (ball 0)

section
open Canonical.Limit (Fills fills)
variable (sc) (lim : ∀ {ι : Type} [Finite ι] {X : ℕ → K.Sub ι}, (∀ i, C (X i)) → k (V.lim X)) {Θ e : ℕ → ℝ}
include sc lim

theorem NearBasis.limit {d w ψ π} {b : ℕ → K.Map (Fin d) (Fin d)} (tθ : Tendsto Θ 𝒰 atTop) (te : Tendsto e 𝒰 (𝓝 0))
    (h : ∀ᶠ i in 𝒰, NearBasis Y C U (Θ i) (e i) w ((ψ : ℕ → _) i) (b i)) (f : Fills V (fun _ => lat (Y.frame (std n w))) ((π : V.K.Map _ _).act (ball 0))) :
    ∃ χ Ψ, Filling.Tends V χ Ψ ∧ (∀ᶠ i in 𝒰, χ i = ψ i) ∧ (∀ i, (χ i).act (ball 0) ≤ ball 0) ∧ IsBasis k U π Ψ := by
  obtain ⟨_, z⟩ := h.exists
  obtain ⟨χ, hχ, eχ⟩ := Model.Const.exists_all (P := fun f : K.Map _ _ => On Uᶜ f.graph ∧ f.act (ball 0) ≤ ball 0) z.map (h.mono fun _ => NearBasis.map)
  obtain ⟨c, hc, ec⟩ := Model.Const.exists_all (P := fun f : K.Map _ _ => C f.graph ∧ On Uᶜ f.graph ∧ f.act (ball 0) ≤ ball 0) z.rational (h.mono fun _ => NearBasis.rational)
  obtain ⟨Ψ, tΨ⟩ := Canonical.Limit.exists_limit sc (hχ · |>.2)
  obtain ⟨B, tB⟩ := Canonical.Limit.exists_limit sc (hc · |>.2.2)
  have r : rk (Y.frame (std n w)) = rk π.range := by simpa using (f.summand sc).2
  refine ⟨χ, Ψ, tΨ, eχ, (hχ · |>.2), tΨ.on (.of_forall (hχ · |>.1)), (fills tΨ).le_ball sc (hχ · |>.2), B,
    ⟨tB.lim ▸ lim (hc · |>.1), tB.on (.of_forall (hc · |>.2.1)), (fills tB).le_ball sc (hc · |>.2.2)⟩, ?_, f.le_of_tendsto sc (fills (tΨ.comp tB)) fun τ => ?_⟩
  · rw [show B.range = span (B.act (ball 0)) by simp]
    refine le_of_tendsto (Canonical.Limit.tendsto_len_ball ((fills tB).le_ball sc (hc · |>.2.2))) ((eventually_gt_atTop 0).mono fun θ p => (div_le_iff₀' p).2 <|
      le_of_tendsto_of_tendsto (tB.tendsto_len sc θ) (by simpa using (te.const_add (rk π.range)).const_mul θ) ?_)
    filter_upwards [h, ec] with i h e
    grw [← r, ← h.rk_le, ← e]; simpa [dep_eq (hc i).2.2] using dep_le_rk p.le (hc i).2.2 ⊥
  simp only [mul_one, div_one]
  refine squeeze_zero' (.of_forall fun _ => len_nonneg ..) ?_ te
  filter_upwards [h, eχ, ec, tθ.eventually_ge_atTop τ] with i h x y l
  rw [x, y]; exact (dep_le_deeper (lat_le_ball _) l).trans h.onto

theorem NearKernel.limit (ground : Cover.Rational.Ground C k₀) {f} {F : V.K.Map ι κ} (tθ : Tendsto Θ 𝒰 atTop) (te : Tendsto e 𝒰 (𝓝 0)) (t : Filling.Tends V f F)
    (int : ∀ i, (f i).act (ball 0) ≤ ball 0) (h : ∀ᶠ i in 𝒰, NearKernel C (Θ i) (e i) c (f i)) : ∃ Z, k Z ∧ exc ⊤ Z ≤ c ∧ Z ≤ F.ker := by
  obtain ⟨Z, h⟩ := h.choice
  obtain ⟨X, kX, eq⟩ := Model.Const.exists_all (P := fun Z : K.Sub ι => C Z) (Class.top _) (h.mono fun _ => And.left)
  choose b kb eb using fun i => ground.exists_basis (ι := ι) (kX i) ((rk_mono le_top).trans_eq rk_top)
  obtain ⟨B, tB⟩ := Canonical.Limit.exists_limit sc fun i => (eb i).trans_le (lat_le_ball _)
  refine ⟨B.range, Class.HasMap.image (P := k.toClass) (show k B.graph from tB.lim ▸ lim kb) (Class.top _), ?_, Lin.Map.image_le_iff.1 ?_⟩
  · have := (((fills tB).congr eb).summand sc).2.const_sub (rk (⊤ : K.Sub ι))
    simpa [excess_of_ge₂] using le_of_tendsto_of_tendsto this (te.const_add c) ((h.and eq).mono fun i h => by simpa [h.2, excess_of_ge₂] using h.1.2.1)
  suffices (F.comp B).act (ball 0) ≤ (0 : V.K.Map ι κ).act (ball 0) by simpa using span.mono this
  refine (fills (t.comp tB)).le_of_tendsto sc (fills .zero) fun τ => ?_
  simp only [mul_one, div_one, act_comp, eb, act_zero]
  refine squeeze_zero' (.of_forall fun _ => len_nonneg ..) ?_ te
  filter_upwards [h, eq, tθ.eventually_ge_atTop τ] with i h x l
  rw [x]; exact (dep_le_deeper (by grw [lat_le_ball, int]) l).trans h.2.2
end

variable (src : Source Q) (ground : Cover.Rational.Ground C k₀) (le : Q.k ≤ C.preimage (Q.emb ())) (near : ∀ {ε f}, N.Near ε f → Q.NearMap ε fun _ y => Bop.val (f y))
  (cU : U.Countable) (dU : Disjoint Y.sites U)
include src ground le near cU dU

set_option maxHeartbeats 400000 in
theorem Diagram.eventually {π F G} (h : Diagram L N U s t u Y.dim rfl π F) (tG : ∀ a, Filling.Tends V ((G : ∀ a, ℕ → _) a) ((F a).comp (scalarMap 1)))
    (iG : ∀ a i, (G a i).act (ball 0) ≤ ball 0) (B : Finset A) (one : 1 ≤ θ) (ε₀ : 0 < ε) (ε₁ : ε ≤ 1) : ∀ᶠ i in 𝒰, ∃ (ψ : ∀ w, _) (b : ∀ w, _), ∀ a ∈ B,
      NearBasis (d := Y.dim (std n (u (t a))) + 1) Y C U θ (6 * ε) (u (t a)) ((ψ : ∀ w, K.Map (Fin (Y.dim (std n (u w)) + 1)) (Fin (Y.dim (std n (u w))))) (t a))
        ((b : ∀ w, K.Map (Fin (Y.dim (std n (u w)) + 1)) (Fin (Y.dim (std n (u w)) + 1))) (t a)) ∧
      NearKernel C θ ((9 + θ) * ε) (rk (Y.frame (std n (u (t a))))) ((ψ (t a)).copair (((Y.act _ _ 1).comp (G a i)).comp (ψ (s a)))) := by
  classical
  have θ₀ : 0 < θ := by positivity
  let T := B.image s ∪ B.image t
  let s' (a : B) : T := ⟨s a, by grind⟩; let t' (a : B) : T := ⟨t a, by grind⟩
  obtain ⟨E, thick⟩ := Finite.exists_le fun w : T => u w
  obtain ⟨Θ, Θ₀, z, v, v₀, bases⟩ := src.exists_bases ground le s' t' (u ·) (h.pos ·) thick one ε₀ ε₁
  choose α fin g hg gen using fun w : T => h.generates w (v := fun k => σ.scale k * v (σ.swap k)) fun k => mul_pos (σ.pos k) (v₀ _)
  obtain ⟨η, η₀, bases⟩ := bases α
  obtain ⟨τ, τ₀, small⟩ := exists_pos_mul_lt ε₀ (Nat.card (Unit × Fin (Y.dim (std n E))))
  choose g' hg' eg using fun w j => exists_scaled τ₀.le (hg w j)
  choose f hf ef using fun a => exists_scaled zero_le_one (h.form a)
  have sub {S} : L.sites ⊆ Y.sites ∪ S := Model.Const.sites_constant.trans_subset le_sup_left
  choose ρ tρ hρ using fun w => exists_integral_lift sc (rowOf_le fun j => value_deep (hg' w j).2.2.1.mem ((hg' w j).2.2.2.mono sub) (hg' w j).2.1) τ₀ cU
    (on_rowOf fun j => On.mono ((FilledFibreForms.Rep.jets L.gauss 0).on (a := ⟨g' w j, ⟨_, (hg' w j).2.2.1.mem⟩, (hg' w j).2.2.2.mono sub⟩) (hg' w j).2.2.2)
      (Set.union_subset (Model.Const.sites_constant.trans_subset dU.subset_compl_right) (by simp)))
  choose φ tφ hφ using fun a => exists_integral_lift (S := ∅) sc (deep_iff.1 (value_deep (hf a).2.2.1.mem ((hf a).2.2.2.mono sub) (hf a).2.1)) one_pos (by simp)
    (Set.compl_empty ▸ on_univ _)
  have col v : Filling.Tends V (fun _ => column Y v E) _ := (Tends.ofMat (.pull Prod.snd)).comp (h.tends_jet v E)
  have joint (a : B) : ∀ᶠ i in 𝒰, IsValue Q ∅ θ Θ η v z (u (t a)) ((ρ (t' a) i).copair ((φ a i).comp (ρ (s' a) i))) := by
    refine eventually_value near (F := Sum.elim (g' (t' a)) (f a * g' (s' a) ·)) (Sum.rec (fun j => have ⟨a, b, c, d⟩ := hg' _ j; ⟨a, b, c, d.mono (by simp)⟩)
      fun j => have ⟨m, b, c, d⟩ := hg' _ j; ⟨mul_mem (hf a).1 m, (hf a).2.1.mul b, (hf a).2.2.1.mul c (sub_add_cancel ..), (hf a).2.2.2.mul (d.mono (by simp))⟩) τ₀ (by simp) ?_
      (fun i => copair_le (hρ _ i).2 (comp_le (hφ a i).2 (hρ _ i).2)) θ₀ Θ₀ η₀ v z
    convert tends_copair (tρ (t' a)) ((tφ a).comp (tρ (s' a))) using 1
    ext; simp [rowOf, L.gauss.value_mul (hf a).2.2.1.mem (hg' _ _).2.2.1.mem ((hf a).2.2.2.mono sub) ((hg' _ _).2.2.2.mono sub)]
  have onto (w : T) : ∀ᶠ i in 𝒰, dep θ ((column Y (u w) E).act (ball 0)) (((ρ w i).left _).act ((σ.jets Y v (std n E)).right _)) ≤ ε := by
    have e : σ.jets Y v (std n E) = (Y.gauss.jet (std n fun k => σ.scale k * v (σ.swap k)) _).act (ball 0) := by
      rw [← Y.gauss.jet_one le_rfl, act_comp, act_one_ball']; rfl
    simp only [e, ← ValuedField.act_right, ball_right, ← act_comp]
    refine (tendsto_dep sc (col _) ((tends_left (tρ w)).comp (tends_right (h.tends_jet ..))) (fun _ => column_le ..) θ).eventually_le_const
      ((len_le_mul_card τ₀.le (le_sup_of_le_left ?_)).trans_lt (by linarith))
    exact twist_le_row (gen w E) (eg w)
  have comm (a : B) := (tendsto_dep_zero sc ((col _).comp (tG a)) (c := fun i => ((φ a i).left _).comp (column Y _ E)) (by
    convert (tends_left (tφ a)).comp (col _) using 1
    have e x := congr($(h.jet_act a E) x)
    simp only [Lin.Map.comp_apply] at e
    ext x p; simp [ef, scalar_comm, e, diag_apply]; exact (congrFun (scalar_apply _ p) ()).symm) θ).eventually_le_const ε₀
  filter_upwards [eventually_all.2 fun w => eventually_value near (hg' w) τ₀ cU (tρ w) (hρ w · |>.2) θ₀ Θ₀ η₀ v z, eventually_all.2 joint, eventually_all.2 onto,
    eventually_all.2 comm] with i val joint onto comm
  obtain ⟨ψ, b, x, y⟩ := bases (ρ · i) (φ · i) (G · i) cU dU (fun w => ⟨(hρ w i).1, (hρ w i).2, val w, onto w⟩) fun a => ⟨(hφ a i).2, iG a i, joint a, comm a⟩
  refine ⟨fun w => if m : w ∈ T then ψ ⟨w, m⟩ else 0, fun w => if m : w ∈ T then b ⟨w, m⟩ else 0, fun a m => ?_⟩
  simp only [show t a ∈ T from (t' ⟨a, m⟩).2, show s a ∈ T from (s' ⟨a, m⟩).2, ↓reduceDIte]
  exact ⟨x (t' ⟨a, m⟩), y ⟨a, m⟩⟩

theorem Diagram.exists_limit [Countable A] {dim e π F} (h : Diagram L N U s t u dim e π F) (onto : t.Surjective)
    (lim : ∀ {ι : Type} [Finite ι] {X : ℕ → K.Sub ι}, (∀ i, C (X i)) → k (V.lim X)) : ∃ ψ : ∀ w, V.K.Map (Fin (dim (std n (u w)) + 1)) _,
      (∀ w, IsBasis k U (π w) (ψ w)) ∧ ∀ a, ∃ Z, k Z ∧ exc ⊤ Z ≤ rk (π (t a)).range ∧ Z ≤ ((ψ (t a)).copair (((F a).comp (scalarMap 1)).comp (ψ (s a)))).ker := by
  classical
  subst e
  choose G tG hG using fun a => exists_integral_lift (b := (F a).comp (scalarMap 1)) (S := ∅) sc (by simpa using act_ball_le (h.act_le a) 1) one_pos (by simp)
    (Set.compl_empty ▸ on_univ _)
  obtain ⟨m, tm, good⟩ := Model.Const.slowly (𝒰 := 𝒰) (l := atTop ×ˢ atTop) <| Frequently.of_forall fun m : Finset A × ℕ =>
    h.eventually src ground le near cU dU (θ := m.2 + 1) (ε := 1 / (m.2 + 1) / (9 + (m.2 + 1))) tG (hG · · |>.2) m.1 (by simp) (by positivity)
      (by rw [div_div, div_le_one (by positivity)]; nlinarith [m.2.cast_nonneg (α := ℝ)])
  obtain ⟨ψ, good⟩ := good.choice
  obtain ⟨b, good⟩ := good.choice
  have tθ : Tendsto (fun i => ((m i).2 + 1 : ℝ)) 𝒰 atTop := tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp tm.snd)
  have tε := tθ.const_div_atTop 1
  replace good a := (good.and (tm.fst.eventually_ge_atTop {a})).mono fun i h => h.1 a (by simpa using h.2)
  have range w := Canonical.Limit.fills (h.tends_one w) |>.congr fun _ => act_one_ball' _
  have rank w : rk (Y.frame (std n (u w))) = rk (π w).range := by simpa using ((range w).summand sc).2
  have each w : ∃ χ Ψ, Filling.Tends V χ Ψ ∧ (∀ᶠ i in 𝒰, χ i = ψ i w) ∧ (∀ i, (χ i).act (ball 0) ≤ ball 0) ∧ IsBasis k U (π w) Ψ := by
    obtain ⟨a, rfl⟩ := onto w
    exact NearBasis.limit sc lim tθ (by simpa using (tε.div_atTop (tendsto_atTop_add_const_left _ 9 tθ)).const_mul 6) ((good a).mono fun _ => And.left) (range _)
  choose χ Ψ tΨ eq int basis using each
  refine ⟨Ψ, basis, fun a => ?_⟩
  rw [← rank, ← h.one_comp]
  refine NearKernel.limit sc lim ground tθ tε (tends_copair (tΨ _) (((h.tends_one _).comp (tG a)).comp (tΨ _)))
    (fun i => copair_le (int _ i) (comp_le (comp_le ((act_one_ball' _).trans_le (lat_le_ball _)) (hG a i).2) (int _ i))) ?_
  filter_upwards [good a, eq (s a), eq (t a)] with i h x y
  rw [mul_div_cancel₀ _ (by positivity)] at h; rw [x, y]; exact h.2

end SteinbergForms.Canonical.PairedFactors
