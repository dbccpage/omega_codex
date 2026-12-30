import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.Fibres.Genericity
import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.Fibres.Lists
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.FibreRestriction

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Fibres
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Rules Frozen
open GaussianFoundations.Fibres (corank sec)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {ι : Type} [Finite ι] {S X : L.Sub ι} {δ ε : ℝ}

variable (Z) in
def cell (n : ℕ) : Z → ℝ := (Rules.exists_thin (Z := Z) (Nat.one_div_pos_of_nat (n := n))).choose

theorem cell_spec (n : ℕ) : Thin (1 / (n + 1)) 1 (cell Z n) ∧ 0 < mass (cell Z n) := (Rules.exists_thin (Z := Z) (Nat.one_div_pos_of_nat (n := n))).choose_spec

theorem cell_thin (d : 0 < δ) : ∀ᶠ n in atTop, Thin δ 1 (cell Z n) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const d).mono fun n => (cell_spec n).1.mono

theorem exists_list {A : L.Sub Unit} (a : c.Alg A) (b : Bdl A) (o : On c.σ.sitesᶜ A) {k : ℕ} (pos : 0 < k) {u : ℕ → Z}
    (apart : Pairwise fun i j => 2 < dist (u i) (u j)) (e : 0 < ε) :
    ∃ m n, dist (sec c.σ k A) ((Finset.range n).inf fun i => c.K k (Z.shift (u i) (cell Z m)) ⊔ (c.tr (u i) A).pow _) < ε := by
  obtain ⟨R, n, r⟩ := exists_on A
  obtain ⟨f, rfl, dis⟩ := exists_frame c pos n
  replace r : On f.Sᶜ A := On.mono r dis.subset_compl_left
  have off : On f.sitesᶜ A := by rw [Rules.Frame.sites, Set.compl_union]; exact On.inter o r
  obtain ⟨δ, d, h⟩ := dist_listed f a off b (div_pos e f.pos)
  obtain ⟨m, thin⟩ := (cell_thin (Z := Z) d).exists
  obtain ⟨n, h⟩ := h _ thin (cell_spec m).2 u apart
  have good : f.Good A := ⟨⟨c.reg_of_alg a, off⟩, b⟩
  have oK φ := f.off (c.on_K f.k φ); have oA u := c.on_tr u r
  refine ⟨m, n, (div_lt_div_iff_of_pos_right f.pos).1 (h.trans_eq' ?_)⟩
  have := f.packing.dist_pack (X := sec c.σ f.k A) (X' := (Finset.range n).inf fun i => c.K f.k (Z.shift (u i) (cell Z m)) ⊔ (c.tr (u i) A).pow _)
    (f.indep (Class.reindex _ (f.off_Γ (f.dom_sheaf good)))) (f.indep (Class.finsetInf _ fun _ _ => Class.sup _ (oK _) (Class.pow _ (oA _))))
  rw [Nat.card_fin] at this
  rw [← this, f.Γ_eq good le_rfl rfl, Finset.apply_inf_eq_inf_comp (pack f.Φ) (fun _ _ => f.packing.packs.pack_inf ..) f.packing.packs.pack_top]
  refine congrArg _ (Finset.inf_congr rfl fun i _ => ?_)
  rw [Function.comp, f.packing.packs.pack_sup (f.indep (oK _)).base (f.indep (Class.pow _ (oA _))).base, f.packing.packs.pack_pow (f.indep (oA _)).symm, pow_unit]; rfl

structure Part (c : GaussianFoundations.Curve L Z) (P : Class L) where
  y : c.Point
  fine : y.Fine
  dom : P ≤ y.Dom
  generic ⦃ι : Type⦄ [Finite ι] ⦃X Y : L.Sub ι⦄ : P X → c.C Y → Tendsto (fun u => exc (y (c.tr u X)) Y) (Frozen.far Z) (𝓝 (exc X Y))

namespace Part
variable {P : Class L} (p : Part c P) (g : Mat ι Unit)

def leg (t : Option Z) : GaussianFoundations.PPoint ⊥ P L := (Frozen.leg p.y t).restrict bot_le le_rfl p.dom

theorem tendsto_excess₂ {Ψ Ψ' : Option Z → L.Sub ι} (h : forms c.C.toClass p.leg Ψ) (h' : forms c.C.toClass p.leg Ψ') :
    Tendsto (fun u => exc (Ψ (some u)) (Ψ' (some u))) (Frozen.far Z) (𝓝 (exc (Ψ none) (Ψ' none))) := by
  suffices t : ∀ {Ψ : Option Z → L.Sub ι}, forms c.C.toClass p.leg Ψ → Tendsto (fun u => rk (Ψ (some u))) (Frozen.far Z) (𝓝 (rk (Ψ none))) from
    (t (Families.sup _ h h')).sub (t h')
  rintro Ψ ⟨κ, _, Y, X, f, m, x, eq⟩
  simp only [eq, rk_form]
  exact (p.generic x (by in_class)).sub (p.generic x m)

theorem exists_near (s : P S) (b : Bdl X) (oS : On c.σ.sitesᶜ S) (oX : On c.σ.sitesᶜ X) (x : P X) {k : ℕ} (pos : 0 < k) {u : ℕ → Z}
    (apart : Pairwise fun i j => 2 < dist (u i) (u j)) (tr : ∀ i, P (c.tr (u i) X)) (ker : ∀ m i, P (c.K k (Z.shift (u i) (cell Z m)))) (e : 0 < ε) :
    ∃ S', p.y.Dom S' ∧ dist (sec c.σ k ((p.y S ⊓ X).map g)) (p.y S') < ε := by
  have const := c.alg_of_const (p.y.const S); have a := p.y.alg (p.dom x)
  obtain ⟨m, n, h⟩ := exists_list (Class.map _ (f := g) (Class.inf _ const a)) (Bdl.map (Bdl.inf (p.y.isBundle_point_apply _) b)) (Class.map _ (Class.inf _ (p.y.on oS) oX)) pos apart e
  simp only [(c.tr _).map_map g (Class.inf _ const a), (c.tr _).map_inf const a, c.tr_const (p.y.const _), dist_eq_excess_add_excess] at h ⊢
  have N : forms c.C.toClass p.leg fun t => (Finset.range n).inf fun i =>
      p.leg t (c.K k (Z.shift (u i) (cell Z m))) ⊔ ((p.y S ⊓ p.leg t (c.tr (u i) X)).map g).pow _ :=
    Families.finsetInf _ fun i _ => Families.sup _ (forms_moved (ker m i)) (Families.pow _ (forms_map (p.y.const S) (tr i) g))
  have Γ : forms c.C.toClass p.leg fun _ => sec c.σ k ((p.y S ⊓ X).map g) := forms_const (GaussianFoundations.Fibres.const_sec ..)
  obtain ⟨z, near⟩ := (((p.tendsto_excess₂ Γ N).add (p.tendsto_excess₂ N Γ)).eventually_lt_const h).exists
  have val {κ : Type} [Finite κ] {Y : L.Sub κ} (h : P Y) : p.y.emb.range (p.leg (some z) Y) := ⟨_, p.y.dom_tr z (p.dom h), rfl⟩
  obtain ⟨S', d, eq⟩ := Class.finsetInf p.y.emb.range (s := .range n) fun i _ => Class.sup _ (val (ker m i))
    (Class.pow _ (Class.map _ (f := g) (Class.inf _ ⟨S, p.dom s, rfl⟩ (val (tr i)))))
  exact ⟨S', d, by rwa [show p.y S' = _ from eq]⟩

end Part

variable (c) in
abbrev field : SubField L := ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩

variable (c) in
def shift (u : Z) : PartialFieldEmb (field c) L := ⟨c.tr u, fun _ _ _ => c.tr_perm ..⟩

theorem exists_sections (g : Mat ι Unit) (s : c.Alg S) (a : c.Alg X) (b : Bdl X) (oS : On c.σ.sitesᶜ S) (oX : On c.σ.sitesᶜ X) (e : 0 < ε) :
    ∃ r, Tendsto (fun u => rk ((S ⊓ c.tr u X).map g)) (Frozen.far Z) (𝓝 r) ∧ ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∃ S' : L.Sub (Fin k), c.Alg S' ∧
      Fills c.σ.sites (r - ε) (2 * ε * mass (cell Z n)) S' ∧
      ∀ᶠ u in Frozen.far Z, exc S' (c.tr u (c.K k (cell Z n)) ⊔ ((S ⊓ c.tr u X).map g).pow _) ≤ 2 * ε * mass (cell Z n) := by
  obtain ⟨u, -, apart⟩ := Rules.exists_spread (Z := Z) (p := fun _ => True) (.of_forall fun _ => trivial)
  obtain ⟨P, count, le, mS, mX, tr, mK, ker⟩ : ∃ P : Class L, P.IsCountable ∧ P ≤ c.Alg ∧ P S ∧ P X ∧ (∀ i, P (c.tr (u i) X)) ∧ (∀ k m, P (c.K k (cell Z m))) ∧
      ∀ k m i, P (c.K k (Z.shift (u i) (cell Z m))) := by
    let A : Bool ⊕ ℕ → L.Sub ι := Sum.elim (bif · then S else X) fun i => c.tr (u i) X
    let B (t : ℕ × ℕ × Option ℕ) : L.Sub (Fin t.1) := c.K t.1 (t.2.2.elim (cell Z t.2.1) fun i => Z.shift (u i) (cell Z t.2.1))
    have h t : (Class.gen A).adjoin B (A t) := Class.le_adjoin _ _ (Class.gen_self A t)
    exact ⟨_, (Class.isCountable_gen A).adjoin B, Class.adjoin_le.2 ⟨Class.gen_le.2 (by rintro ((_ | _) | _); exacts [a, s, c.alg_tr _ a]), fun _ => c.alg_K _ _⟩,
      h (.inl true), h (.inl false), fun i => h (.inr i), fun k m => Class.adjoin_self _ B (k, m, none), fun k m i => Class.adjoin_self _ B (k, m, some i)⟩
  obtain ⟨y, fine, dom, gen⟩ := exists_part c count le
  let p : Part c P := ⟨y, fine, dom, gen⟩
  let A := (y S ⊓ X).map g
  have alg : c.Alg A := Class.map _ (Class.inf _ (c.alg_of_const (y.const S)) a)
  have bdl : Bdl A := Bdl.map (Bdl.inf (y.isBundle_point_apply _) b)
  have off : On c.σ.sitesᶜ A := Class.map _ (Class.inf _ (y.on oS) oX)
  have form := forms_map (e := p.leg) (y.const S) mX g
  have dS := dom mS; have dX z := y.dom_tr z (dom mX)
  have dA z : y.Dom ((S ⊓ c.tr z X).map g) := Class.map _ (Class.inf _ dS (dX z))
  have yA z : y ((S ⊓ c.tr z X).map g) = (y S ⊓ p.leg (some z) X).map g := by rw [y.emb.map_map g (Class.inf _ dS (dX z)), y.emb.map_inf dS (dX z)]; rfl
  refine ⟨rk A, ?_, ?_⟩
  · have := p.tendsto_excess₂ form (forms_const (Class.bot _))
    simp only [excess_bot₂, ← yA, y.emb.rk_eq (dA _)] at this; exact this
  obtain ⟨δ, d, val⟩ := values alg bdl off e
  obtain ⟨Ω, _, v, x, -, t, h⟩ := exists_pure fine
  filter_upwards [cell_thin (Z := Z) d] with n thin
  have small := mul_pos e (cell_spec (Z := Z) n).2
  filter_upwards [eventually_gt_atTop 0, enough (Ω := Ω) alg bdl off e small] with k pos enough
  obtain ⟨S', dS', near⟩ : ∃ S', y.Dom S' ∧ dist (sec c.σ k A) (y S') < _ := p.exists_near g mS b oS oX mX pos apart tr (ker k) small
  refine ⟨S', y.alg dS', ?_, ?_⟩
  ·
    suffices h : Fills c.σ.sites (rk A - ε) (2 * ε * mass (cell Z n)) (c.tr t S') by
      simpa using show Fills _ _ _ (c.tr t⁻¹ _) from h.map (shift c t⁻¹) (c.alg_tr t (y.alg dS'))
    intro Y o
    have close := (excess_le_dist₂ ..).trans ((x.dist_le (x.le (GaussianFoundations.Fibres.const_sec ..)) (x.le (y.const _))).trans near.le)
    specialize enough x _ (v.on o)
    grw [← v.excess_spec_le, ← (h S').1, (h S').2 dS']
    rw [show corank (v Y) = corank Y by simp [corank]] at enough
    linarith [excess_triangle₄ (x (sec c.σ k A)) (x (y S')) (v Y)]
  refine ((p.tendsto_excess₂ (forms_const (y.const S')) (Families.sup _ (forms_moved (mK k n)) (Families.pow _ form))).eventually_le_const
    (u := 2 * ε * mass (cell Z n)) ?_).mono fun z h => ?_
  · change exc (y S') (c.K k (cell Z n) ⊔ A.pow _) < _
    grw [excess_triangle₄ _ (sec c.σ k A), val _ thin, excess_le_dist₂, dist_comm]; linarith
  have dK := y.dom_tr z (dom (mK k n))
  rwa [← y.emb.exc_apply_apply dS' (Class.sup _ dK (Class.pow _ (dA z))), y.emb.map_sup dK (Class.pow _ (dA z)), y.emb.map_pow (dA z), yA]

end Maass.Legs.ReciprocityClassField.Fibres
