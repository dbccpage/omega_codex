import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SmithForm
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Representatives
import Gln.GaussianModel.MaassForms.Congruence.Smoothing.CountableSites

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
open Filter hiding mem_bot mem_sup mem_inf_iff

theorem relImage_of_le {K : Lin} {ι κ : Type} [Finite ι] [Finite κ] {R R' : K.Sub (ι ⊕ κ)} {X} (l : R ≤ R') (u : R'.comap .inr = ⊥)
    (x : X ≤ R.map .fst) : R'.relImage X = R.relImage X := by
  refine le_antisymm (fun y m => ?_) (by gcongr)
  obtain ⟨a, m, r⟩ := mem_relImage.1 m
  obtain ⟨b, s⟩ := mem_map_fst.1 (x m)
  have : y - b ∈ R'.comap .inr := mem_comap_inr.2 (by simpa using r.sub (show R'.Rel a b from l s))
  exact mem_relImage.2 ⟨a, m, by simp_all [sub_eq_zero]⟩

variable {K : Lin} [Tensor K] [ValuedField K] {R : K.Sub (Unit ⊕ Unit)} {ε : ℝ}

theorem exists_bounded_basis (h : GraphIso R ⊥ ⊤ ⊥ ⊤) (e : 0 < ε) :
    ∃ (Λ : K.Mod Unit) (b : Basis Λ (⊤ : K.Sub Unit)), Λ ≋ ball 0 ∧ exc R b.rel ≤ ε := by
  let a : Basis _ ⊤ := ⟨R, h.source, h.kernel, rfl⟩
  have s := a.iso.target.symm.trans h.target
  obtain ⟨A, -, small, w⟩ := exists_comm_near (M := ball 0) (s.trans (by simp)) ((a.iso.slack.symm.trans h.slack).trans (by simp)) e
  obtain ⟨C, c, d⟩ := exists_integral_compl (le_top (a := R.relPreimage A))
  obtain ⟨C', c', d'⟩ := exists_integral_compl (le_top (a := A))
  have r : rk (R.relPreimage A) = rk A := by simpa using h.symm.rk_relImage A
  have i := IsCompl.mk (disjoint_of_red d) (codisjoint_iff.2 c)
  obtain ⟨U, u, -, image⟩ := exists_integral_iso (E := C) (A := C')
    (by linarith [rk_add_of_isCompl i, rk_add_of_isCompl ⟨disjoint_of_red d', codisjoint_iff.2 c'⟩])
  let R' := A.comap .snd ⊓ R ⊔ U
  have fst : R'.map .fst = ⊤ := by rw [Lin.Sub.map_sup, u.source]; exact c
  have slack : R'.comap .inr = ⊥ := bot_unique fun y m => by
    obtain ⟨v, p, v', q, k⟩ := Lin.Sub.mem_sup.1 (mem_comap_inr.1 m)
    have k₁ : (fun j => v (.inl j)) = -fun j => v' (.inl j) := funext fun j => eq_neg_of_add_eq_zero_left congr($k (.inl j))
    rw [mem_iff_rel] at p q
    have z : (fun j => v (.inl j)) = 0 := mem_bot.1 (i.disjoint.le_bot ⟨mem_map_fst.2 ⟨_, p⟩, k₁ ▸ u.mem_source.2 ⟨_, q.neg⟩⟩)
    rw [z] at p k₁; rw [neg_eq_zero.1 k₁.symm] at q
    exact mem_bot.2 (funext fun j => congr($k (.inr j)).symm.trans
      (by simp [congr($(mem_bot.1 (h.mem_slack.2 p.2)) j), congr($(mem_bot.1 (u.mem_slack.2 q)) j)]))
  have sl : (sub R').comap .inr = ⊥ := by rw [← Hom.map_comap, slack]; simp
  have E : (sub R').relImage (ball 0) = (sub R).relImage (ball 0) ⊓ sub A ⊔ lat C' := by
    have k : (ball 0 : K.Mod Unit) = lat (R.relPreimage A) ⊔ lat C := by rw [← (disjoint_red_iff.1 d).2, c, lat_top]
    have g : GraphIso (sub R') _ _ _ _ := ⟨rfl, rfl, rfl, rfl⟩
    nth_rw 1 [k]
    rw [g.relImage_sup (by simp [← Hom.map_map, fst]), ← image,
      relImage_of_le (sub.mono le_sup_left) sl (by rw [← Hom.map_map]; exact inf_le_left),
      relImage_of_le (sub.mono le_sup_right) sl (by rw [← Hom.map_map, u.source]; exact inf_le_left), ← u.source]
    congr 1 <;> ext <;> simp only [lat, Hom.map_inf, Hom.map_comap, Hom.map_map, Hom.map_relPreimage, mem_relImage, mem_relPreimage, mem_inf, rel_inf,
      rel_comap_snd, mem_map_fst] <;> grind
  have W : (sub R').relImage (ball 0) ≋ ball 0 := by
    have k : (ball 0 : K.Mod Unit) = ball 0 ⊓ sub A ⊔ lat C' := by rw [inf_comm, ← lat, ← (disjoint_red_iff.1 d').2, c', lat_top]
    rw [E]; nth_rw 2 [k]
    constructor <;> gcongr ?_ ⊔ _
  have snd : R'.map .snd = ⊤ := by simpa [Hom.map_relImage, relImage_top] using W.2.span_le
  refine ⟨_, ⟨R', fst, ?_, rfl⟩, W, ?_⟩
  · simpa using GraphIso.rk_sub ⟨fst, rfl, snd, slack⟩
  · have r₁ := rk_map_le .fst (A.comap .snd ⊓ R)
    have r₂ := (Lin.Map.ofGraph R h.source h.slack).rk_graph
    refine (excess_mono₃ le_rfl le_sup_left).trans ?_
    rw [s, excess_of_ge₂ le_top] at small
    rw [excess_of_ge₂ inf_le_right]
    change rk (R.relPreimage A) ≤ _ at r₁
    simp at small r₂; linarith

theorem exists_lim_basis {I : Type} {𝒰 : Ultrafilter I} [u : Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {t}
    (V : ValuedLimit 𝒰 K t) {R : V.K.Sub (Unit ⊕ Unit)} (h : GraphIso R ⊥ ⊤ ⊥ ⊤) :
    ∃ (Λ : ∀ i, (K i).Mod Unit) (b : ∀ i, Basis (Λ i) (⊤ : (K i).Sub Unit)), (∀ i, Λ i ≋ ball 0) ∧ (HasLim fun i => (b i).rel) ∧ (V.lim fun i => (b i).rel) = R := by
  obtain ⟨Z, z, rfl⟩ := V.exists_lim R
  obtain ⟨⟨S, c, o⟩, n, large⟩ := And.intro z.out u.1
  obtain ⟨T, c', -, room⟩ := Congruence.Smoothing.exists_room c Set.countable_empty (by simp)
  choose a _ bij near using fun i => (rich_top (Ω := K i)).exists_bijective_near (R := Z i) trivial
  have (i : I) : ∃ (Λ : (K i).Mod Unit) (b : Basis Λ (⊤ : (K i).Sub Unit)), Λ ≋ ball 0 ∧ On T b.rel ∧ exc (Z i) b.rel ≤ dist (a i).graph (Z i) + 1 / (n i + 1) := by
    obtain ⟨Λ, b, w, e⟩ := exists_bounded_basis (R := (a i).graph) (ε := 1 / (n i + 1)) ⟨by ext; rw [mem_map_fst]; simp,
      by ext; rw [mem_comap_inl]; simp [map_eq_zero_iff _ (bij i).1], by ext x; rw [mem_map_snd]; simpa using (bij i).2 x,
      by ext; rw [mem_comap_inr]; simp [eq_comm]⟩ (by positivity)
    obtain ⟨U, c, on⟩ := Site.exists_large (eventually_on b.rel)
    obtain ⟨g, fix, into⟩ := room U c
    refine ⟨_, b.copy g rfl (by simp), ⟨by simpa using w.1.move g, by simpa using w.2.move g⟩, On.mono (On.image on g) into, ?_⟩
    nth_rw 1 [← On.fixed (o i) fix]
    grw [Basis.copy_rel, (perm g).excess_hom_eq, excess_triangle₄ _ (a i).graph, e, dist_comm, excess_le_dist₂]
  choose Λ b w on e using this
  have := HasLim.of_on c' on
  have k (f : Mat Unit (Unit ⊕ Unit)) (e : (V.lim Z).comap f = ⊥) := V.lim_eq_bot_iff.1 (bot_unique (e ▸ V.lim_comap_le Z f))
  have r : rk (V.lim Z) = 1 := by simpa using (Lin.Map.ofGraph _ h.source h.slack).rk_graph
  refine ⟨Λ, b, w, this, (eq_of_le_of_rk_le (V.lim_le_of_tendsto (squeeze_zero (by simp) (fun i => (e i).trans (add_le_add (near i) le_rfl)) ?_)) ?_).symm⟩
  · simpa [r] using ((((k _ h.kernel).add (k _ h.slack)).const_mul 2).add ((V.tendsto_rk Z).const_sub 1)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp large)
  · exact V.rk_lim_le (.of_forall fun i => by simpa [r] using (Lin.Map.ofGraph _ (b i).source ((b i).iso.slack.trans (core_eq_bot (w i).1))).rk_graph.le)

end RankTwoForms.Leaf.Near
