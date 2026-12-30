import Gln.Results.AllFields.SatoTateIndependence.ComponentField

set_option autoImplicit false

noncomputable section

open Filter Function
open GeneralLinearForms.Unique (Cpt tr)

namespace SectionsAndComplements.Close.Gr.Two
open LocalLanglandsTheory MainClauses.ArithmeticGeometry AgreeP
open Lift (U)
open Joint (image toImage compact_image)
open Name (down)

theorem AgreeP.untwisted (sy : St_system) (al : St_alike) : ForPairs fun σ σ' _ _ γ γ' => ∀ (H : Cpt) (φ : _ →ₜ* H) (φ' : _ →ₜ* H), Matched (sys σ γ) (sys σ' γ') φ φ' →
    Gb.Untwisted σ' φ' → Gb.Untwisted σ φ := by
  intro F _ _ _ _ _ D D' k k' _ _ σ σ' θ θ' γ γ' l l' a a' H φ φ' m u χ t η par fr
  obtain ⟨pair, tw⟩ := sy F D D' k k' σ σ' θ θ' γ γ' l l' a a'
  obtain ⟨χ', h⟩ := (al _ _ _ _ H H φ φ' pair m).2 1 χ
  exact u χ' t η ((tw 1 η _ _ par).2 h) fr

theorem s_agree : St_generic → St_system → St_alike → St_same → St_agree := by
  intro gen sy al sa F _ _ _ _ _ D D' k k' _ _ σ σ' θ θ' γ γ' l l' a a' H I _ n p φ φ' bij tw
  obtain ⟨_, _, _, generic, -⟩ := gen F
  have := generic.td
  have pair := (sy F D D' k k' σ σ' θ θ' γ γ' l l' a a').1
  have one (h : H) (e : ∀ i, p i h = 1) : h = 1 := bij.1 (funext fun i => (e i).trans (map_one _).symm)
  have m : Matched (sys σ γ) (sys σ' γ') φ φ' := ⟨I, n, p, p, one, one, tw⟩
  have m' : Matched (sys σ' γ') (sys σ γ) φ' φ := ⟨I, n, p, p, one, one, fun i => symm (tw i)⟩
  have alike := (al _ _ _ _ H H φ φ' pair m).1
  have same := sa _ _ _ _ H H φ φ' generic pair m
  have := compact_image φ
  have := compact_image φ'
  have := compact_image (φ.prod γ)
  have := compact_image (φ'.prod γ')
  obtain ⟨N, J, inj⟩ := faithful p bij.1
  obtain ⟨e, laws, rel, cl, fr⟩ := classes alike J inj
  have ht (x : image φ) (y : image φ') (h : e (.mk x) = .mk y) (i) : tr (p i) x = tr (p i) y := twin (X := sys σ γ) (Y := sys σ' γ') φ φ' (p i) (tw i) ((rel x y).1 h)
  obtain ⟨j, hj, sj, ej, cj⟩ := first (X := sys σ γ) φ
  obtain ⟨j', hj', sj', ej', cj'⟩ := first (X := sys σ' γ') φ'
  obtain ⟨_, _, -, ⟨-, ov', -⟩, -⟩ := same.aligned
  obtain ⟨L, r, q', fd, gal, sr, hr, hq', ker⟩ := field (G := ⟨image (φ'.prod γ')⟩) (down _) ov'.1 j' sj' J inj
  obtain ⟨q, comp, hq, aligned⟩ := align p bij ht (G := ⟨image (φ.prod γ)⟩) (G' := ⟨image (φ'.prod γ')⟩) (Γ := AuxiliaryCompactGroup F) j j' r q' same sj sr hq' (fun y => (ker y).1)
    fun g g' h => (rel _ _).2 (rel_map j j' cj cj' h)
  have comp' := components (G := ⟨image (φ'.prod γ')⟩) (Γ := AuxiliaryCompactGroup F) ov' j' q' (fun s => ((sr.comp ov'.1) s).elim fun g h => ⟨j' g, (hq' g).trans h⟩) ker
  have f : HasField θ φ L q := ⟨fd, gal, comp, fun z x => by
    rw [← a.2 z, show q (toImage φ z) = r (γ z) from (congrArg q (ej z)).symm.trans (hq _)]
    exact hr _ x⟩
  have f' : HasField θ' φ' L q' := ⟨fd, gal, comp', fun z x => by
    rw [← a'.2 z, show q' (toImage φ' z) = r (γ' z) from (congrArg q' (ej' z)).symm.trans (hq' _)]
    exact hr _ x⟩
  refine ⟨L, q, q', e, ⟨f, f', fun _ _ => unique (fun g => (pair.left.onto g).imp fun z h => (a.2 z).symm.trans h) f⟩, laws,
    fr.mono fun v h z z' b b' => h _ _ ⟨z, b, .refl _⟩ ⟨z', b', .refl _⟩,
    ⟨untwisted sy al F D' D k' k σ' σ θ' θ γ' γ l' l a' a H φ' φ m', untwisted sy al F D D' k k' σ σ' θ θ' γ γ' l l' a a' H φ φ' m⟩, aligned, ?_⟩
  rintro ⟨M, T, iT, c⟩
  obtain ⟨C, cC, fn, forth, back, frob⟩ := graph (X := sys σ γ) (Y := sys σ' γ') φ φ' T iT pair.right.ex c
  refine whole p bij ht q q' cl C cC fn (sj.forall.2 fun u => ?_) (sj'.forall.2 fun u' => ?_) alike.1.1 ((frob.and fr).mono fun v h u ⟨z, b, c⟩ => ?_)
  · obtain ⟨u', s, h⟩ := forth u
    exact ⟨j' u', h _ _ (hj u) (hj' u'), (hq' u').trans ((congrArg r s).trans (hq u).symm)⟩
  · exact (back u').elim fun u h => ⟨j u, h _ _ (hj u) (hj' u')⟩
  · obtain ⟨y, cy, w⟩ := h.1 z b
    exact ⟨_, w, c, h.2 _ _ ⟨z, b, .refl _⟩ cy⟩

end SectionsAndComplements.Close.Gr.Two
