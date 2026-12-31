import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.MinimalPolynomialRoot
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.PoleLengths
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.IntegralComplements
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift
import Gln.GaussianModel.Foundations.Galois.NormalBasis.TameElements
import Gln.GaussianModel.MaassForms.RichFields.CauchyCriterion
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Topology ValuedField GaussianFoundations.Nullstellensatz

variable {K L Ω : Lin} [Tensor K] [Tensor L] [Tensor Ω] [Complete Ω] {ι κ : Type} [Finite ι] [Finite κ] {i : SitedFieldEmbedding K L}

namespace Stable
variable {z : Galois.Point K Ω} (P : Stable i z) {A : L.Sub ι} {X : Ω.Sub ι}

def value (A : L.Sub ι) : Ω.Sub ι := ⨆ X : {X // P.Mem A X}, X.1

theorem le_value (h : P.Mem A X) : X ≤ P.value A := le_iSup (fun X : {X // P.Mem A X} => X.1) ⟨X, h⟩

theorem image_value {a : K.Map ι κ} {a' : Ω.Map ι κ} {B} (e : z a.graph = a'.graph) (l : (i.onMap a).image A ≤ B) : a'.image (P.value A) ≤ P.value B :=
  Lin.Map.image_le_iff.2 (iSup_le fun X => Lin.Map.image_le_iff.1 (P.le_value (P.image e X.2 l le_rfl)))

theorem value_perm (g) (A : L.Sub ι) : P.value (perm g A) = perm g (P.value A) :=
  have l g (A : L.Sub ι) : P.value (perm g A) ≤ perm g (P.value A) := iSup_le fun X => by simpa using (perm g).mono (P.le_value (P.copy g⁻¹ X.2))
  (l g A).antisymm (by simpa using (perm g).mono (l g⁻¹ (perm g A)))

def lax (top : P.Mem (⊤ : L.Sub Unit) ⊤) (bot : ∀ {ι : Type} [Finite ι], P.value (⊥ : L.Sub ι) = ⊥) : Lax L Ω where
  toFun := P.value
  map_top {ι} _ := top_unique fun x _ => by
    classical
    have := Fintype.ofFinite ι
    rw [← Finset.univ_sum_single x]
    exact sum_mem fun k _ => P.le_value (P.map (.of fun x j => if j = k then x () else 0) top le_top le_rfl) ⟨fun _ => x k, trivial, by ext; simp [Pi.single_apply]⟩
  map_bot := bot
  le_comap l := iSup_le fun X => map_le_iff.1 (P.le_value (P.map _ X.2 (map_le_iff.2 l) le_rfl))

end Stable

variable [ValuedField K] [Complete L] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {ρ : Action G L}

theorem exists_lax (fix : ρ.fixed = i.range) (A : L.Sub ι) : ∃ (E : Extension K.Res) (ψ : Lax L E.Ω), rk A ≤ rk (ψ A) ∧
    (∀ {ι : Type} [Finite ι] (g) (B : L.Sub ι), ψ (perm g B) = perm g (ψ B)) ∧ (∀ {ι : Type} [Finite ι] {B : L.Sub ι}, ρ.Tame B → rk (ψ B) ≤ rk B) ∧
    ∀ {ι : Type} [Finite ι] (Z : K.Sub ι), E.j (red Z) ≤ ψ (i Z) := by
  wlog n : Nonempty ι generalizing ι
  · obtain ⟨E, ψ, -, h⟩ := this (⊥ : L.Sub Unit) inferInstance
    have := not_nonempty_iff.1 n
    exact ⟨E, ψ, (rk_le_card A).trans (by simp), h⟩
  obtain ⟨S, s, o⟩ := exists_on A
  obtain ⟨a, Q, ka, kQ, oQ, inj, range⟩ : ∃ (a : K.Map Unit ι) (Q : K.Sub Unit), Data.const.HasMap a ∧ Data.const Q ∧ On Sᶜ Q ∧ a.ker = ⊥ ∧ a.range = Q.pow ι := by
    obtain ⟨Φ, p, k⟩ := (const_isRich (K := K)).packings ι
    obtain ⟨g, o⟩ := exists_on_compl s Φ
    replace p := (p.perm g).packs; replace k := SubField.perm_mem _ g k
    generalize perm g Φ = Φ at *
    choose f m using p.target
    have e x y : Sum.elim x y ∈ Φ ↔ f y = x := ⟨fun n => (p.eq_iff (m y) n).2 rfl, fun e => e ▸ m y⟩
    obtain ⟨a, rfl⟩ : ∃ a : K.Map Unit ι, ⇑a = f := ⟨⟨f, Φ.relSymm, fun y x => rel_relSymm.trans (e x y)⟩, rfl⟩
    refine ⟨a, _, ?_, Class.packBase _ k, Class.packBase _ o, by ext y; simpa using p.zero_iff (m y), by ext; rw [← p.source]; simp [e]⟩
    rw [Class.HasMap, show a.graph = Φ.comap (.pair .snd .fst) by ext; simp [Lin.Map.mem_graph, e]]; exact Class.comap _ k
  obtain ⟨E, P, X, top, m, large, small⟩ := exists_stable fix red ((i.onMap a).preimage A)
  have le {ι : Type} [Finite ι] {B : L.Sub ι} (t : ρ.Tame B) : rk (P.value B) ≤ rk B :=
    have : Nonempty {X // P.Mem B X} := ⟨⊥, P.map 0 top (map_le_iff.2 fun _ _ => by simp) bot_le⟩
    iSup_of_directed (p := (rk · ≤ rk B)) (fun X Y => ⟨⟨_, P.sup X.2 Y.2⟩, le_sup_left, le_sup_right⟩) (isClosed_le (by fun_prop) (by fun_prop)) fun X => small X.2 t
  have val {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} {a' : K.Res.Map ι κ} (e : red a.graph = a'.graph) :
    E.j.toPoint.comp red a.graph = (E.j.onMap a').graph := (congrArg (E.j ·) e).trans (Hom.map_graph _)
  refine ⟨E, P.lax top (eq_of_le_of_rk_le bot_le (by simpa using le (ρ.tame_of_fixed (Class.bot _)))).symm, ?_, P.value_perm, le, fun {ι} _ Z => ?_⟩
  · let σ := (hasConstants K).emb
    have l := P.le_value (P.image (val (σ.graph_onMap ka).symm) m (Lin.Map.image_le_iff.2 le_rfl) le_rfl)
    have r : (E.j.onMap (σ.onMap a)).range = (E.j (red Q)).pow ι := by simpa [σ.map_image ka (Class.top _), kQ] using! congr(E.j (σ $range))
    have k := rk_mono (le_inf l ((Lin.Map.image_mono _ le_top).trans r.le))
    rw [Lin.Map.rk_image_eq _ _ ((Lin.Map.injective_iff _).2 (by simpa [σ.map_preimage ka (Class.bot _)] using congr(E.j (σ $inj)))),
      rk_inf_pow (On.indep_compl ((on_iff s).2 fun g f => by rw [← P.value_perm, On.fixed o f]) (E.j.on (red.on oQ))), E.j.rk_eq, red.rk_eq] at k
    have e := (i.onMap a).rk_image_le ((i.onMap a).preimage A)
    rw [Lin.Map.image_preimage, show (i.onMap a).range = (i Q).pow ι by simpa using congr(i $range), inf_comm, rk_inf_pow (On.indep_compl o (i.on oQ)), i.rk_eq] at e
    exact le_of_mul_le_mul_right (e.trans (large.trans k)) ((rk_nonneg Q).lt_of_ne' fun z => by simpa [inj, range, z] using a.rk_ker_add_range)
  · obtain ⟨C, -, c⟩ := exists_const_isCompl (red Z)
    obtain ⟨R, l, e⟩ := exists_red_le (F := (projAlong c).graph) (B := Z.comap .snd) fun v m => by rw [red.map_comap_snd]; simp [← Lin.Map.mem_graph.1 m]
    obtain ⟨b, rfl⟩ := exists_graph_of_poleLen (X := R) (by simp [poleLen_eq_zero.2 (e ▸ Lin.Map.graph_total _)]) (by rw [← red.rk_eq, e, Lin.Map.rk_graph])
    have r : b.range ≤ Z := Lin.Map.image_le_iff.2 fun x _ => by simpa using l (x := Sum.elim x (b x)) (Lin.Map.mem_graph.2 rfl)
    have := P.image_value (A := ⊤) (B := i Z) (val e) (by simpa using i.mono r)
    rwa [show P.value (⊤ : L.Sub ι) = E.j ⊤ from ((P.lax top (eq_of_le_of_rk_le bot_le (by simpa using le (ρ.tame_of_fixed (Class.bot _)))).symm).map_top).trans (by simp),
      ← Hom.map_image, image_projAlong, top_sup_eq, top_inf_eq] at this

omit [ValuedField K] in
theorem exists_point_of_tame (ψ : Lax L Ω) (copy : ∀ {ι : Type} [Finite ι] (g) (B : L.Sub ι), ψ (perm g B) = perm g (ψ B))
    (r : ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, ρ.Tame B → rk (ψ B) = rk B) :
    ∃ z : Galois.Point L Ω, ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, ρ.Tame B → z B = ψ B := by
  have image {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A : L.Sub ι} (t : ρ.Tame A) : ρ.Tame (A.map f) := fun ε p => by
    obtain ⟨Y, l, h⟩ := t ε p
    have k : A ≤ Y := by simpa using h.self_of_nhds
    have := excess_map_le₃ f Y A
    rw [excess_of_ge₂ k, excess_of_ge₂ (map_mono f k)] at this
    exact ⟨Y.map f, by linarith, h.mono fun g l => by simpa using map_mono f l⟩
  have le {ι : Type} [Finite ι] {A B : L.Sub ι} (s : ρ.Tame A) (t : ρ.Tame B) : exc (ψ A) (ψ B) ≤ exc A B := by
    rw [exc, exc, r t, ← r (B := A ⊔ B) (Lin.Sub.sup_eq_map A B ▸ image _ (s.prod t))]; gcongr; exact ψ.sup_le ..
  have dense {ι : Type} [Finite ι] (X : L.Sub ι) : ∃ A : ℕ → L.Sub ι, (∀ n, ρ.Tame (A n)) ∧ Filter.Tendsto A .atTop (𝓝 X) :=
    (mem_closure_iff_seq_limit (s := {A | ρ.Tame A})).1 (Metric.mem_closure_iff.2 fun ε p => (ρ.exists_tame (on_univ X) p).imp fun _ h => ⟨h.1, h.2.2⟩)
  have ex {ι : Type} [Finite ι] (X : L.Sub ι) : ∃ Y, ∀ A, ρ.Tame A → dist (ψ A) Y ≤ dist A X := by
    obtain ⟨A, t, l⟩ := dense X
    have d {A B : L.Sub ι} (s : ρ.Tame A) (t : ρ.Tame B) : dist (ψ A) (ψ B) ≤ dist A B := by simpa only [dist_eq_excess_add_excess] using add_le_add (le s t) (le t s)
    obtain ⟨Y, k, -⟩ := exists_tendsto_of_dist_le_add (tendsto_iff_dist_tendsto_zero.1 l) fun m n => (d (t m) (t n)).trans (dist_triangle_right ..)
    exact ⟨Y, fun B s => le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist k) (tendsto_const_nhds.dist l) fun n => d s (t n)⟩
  choose z near using @ex
  have lim {ι : Type} [Finite ι] {X : L.Sub ι} {A : ℕ → L.Sub ι} (t : ∀ n, ρ.Tame (A n)) (l : Filter.Tendsto A .atTop (𝓝 X)) :
      Filter.Tendsto (fun n => ψ (A n)) .atTop (𝓝 (z X)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => near X _ (t n)) (tendsto_iff_dist_tendsto_zero.1 l))
  have eq {ι : Type} [Finite ι] {B : L.Sub ι} (t : ρ.Tame B) : z B = ψ B := by simpa [eq_comm] using near B B t
  refine ⟨⟨⟨⟨z, (eq (ρ.tame_of_fixed (Class.top _))).trans ψ.map_top, (eq (ρ.tame_of_fixed (Class.bot _))).trans ψ.map_bot, fun {_ _ _ _ f X Y} h => ?_⟩,
    fun X => ?_⟩, fun g X => ?_⟩, eq⟩ <;> obtain ⟨A, t, l⟩ := dense X
  · obtain ⟨B, s, k⟩ := dense Y
    have c {M : Lin} [Ranked M] : Continuous fun v : M.Sub _ × M.Sub _ => exc (v.1.map f) v.2 := by fun_prop
    have := le_of_tendsto_of_tendsto' ((c.tendsto _).comp ((lim t l).prodMk_nhds (lim s k))) ((c.tendsto _).comp (l.prodMk_nhds k))
      fun n => (excess_mono₃ (ψ.map_le (A n) f) le_rfl).trans (le (image f (t n)) (s n))
    exact map_le_iff.1 (excess_eq_zero₂.1 ((this.trans (excess_eq_zero₂.2 (map_le_iff.2 h)).le).antisymm (exc_nonneg ..)))
  · exact tendsto_nhds_unique (((continuous_rk.tendsto _).comp (lim t l)).congr fun n => r (t n)) ((continuous_rk.tendsto _).comp l)
  · refine tendsto_nhds_unique ((lim (A := fun n => perm g (A n)) (fun n ε p => ?_) (((perm g).continuous.tendsto _).comp l)).congr fun _ => copy ..)
      (((perm g).continuous.tendsto _).comp (lim t l))
    obtain ⟨Y, h⟩ := t n ε p
    exact ⟨perm g Y, by simpa using h⟩

theorem exists_point_over (fix : ρ.fixed = i.range) :
    ∃ (E : Extension K.Res) (z : Galois.Point L E.Ω), ∀ {ι : Type} [Finite ι] (Z : K.Sub ι), z (i Z) = E.j (red Z) := by
  classical
  let I := Finset (Σ n, {A : L.Sub (Fin n) // ρ.Tame A})
  choose E ψ large copy small base using fun s : I => exists_lax fix (sigma fun A : s => A.1.2.1)
  let 𝒰 : Ultrafilter I := .of .atTop
  have lim {ι : Type} [Finite ι] (A : L.Sub ι) : HasLim fun s => ψ s A := by
    obtain ⟨S, c, o⟩ := exists_on A
    exact .of_on c fun s => (on_iff c).2 fun g f => by rw [← copy, On.fixed o f]
  obtain ⟨Ω, _, _, ⟨j⟩⟩ := exists_complete (FieldUltraproduct 𝒰 fun s => (E s).Ω)
  let Ψ : Lax L (FieldUltraproduct 𝒰 fun s => (E s).Ω) := ⟨fun A => ulim 𝒰 fun s => ψ s A, by simp, by simp,
    fun l => by rw [← ultralimit_comap]; exact ultralimit_mono₄ (.of_forall fun s => (ψ s).le_comap l)⟩
  obtain ⟨z, e⟩ := exists_point_of_tame (ρ := ρ) (j.toLax.comp Ψ) (by simp [Ψ, copy]) fun {ι _ B} t => by
    rw [Lax.comp_apply, j.rk_eq]
    let e := Finite.equivFin ι
    have t' : ρ.Tame (B.reindex e) := fun ε p => let ⟨Y, l, h⟩ := t ε p; ⟨Y.reindex e, by simpa, h.mono fun g l => by rw [Lax.map_reindex]; exact comap_mono _ l⟩
    refine rk_ultralimit_eq (tendsto_const_nhds.congr' (Ultrafilter.of_le _ ((Filter.eventually_ge_atTop {⟨_, _, t'⟩}).mono fun s m => ?_)))
    have k := large s
    rw [Lax.map_sigma, rk_sigma, rk_sigma] at k
    have l (A : s) (_ : A ∈ Finset.univ) := small s A.1.2.2
    simpa using ((Finset.sum_eq_sum_iff_of_le l).1 (k.antisymm' (Finset.sum_le_sum l)) ⟨_, Finset.singleton_subset_iff.1 m⟩ (by simp)).symm
  refine ⟨⟨Ω, j.comp (.ulim 𝒰 fun s => (E s).j)⟩, z, fun Z => ?_⟩
  have t := ρ.tame_of_fixed (fix.ge (i.range_self Z))
  exact (e t).trans (congrArg (fun X => j (ulim 𝒰 X)) (funext fun s => (eq_of_le_of_rk_le (base s Z) (by simpa using small s t)).symm))

end RankTwoForms.Eigen
