import Gln.GaussianModel.Foundations.Lines.Closure.Specialisation
import Gln.GaussianModel.Foundations.Galois.Main

noncomputable section
namespace GaussianFoundations.NewPoints
open Galois Lin.Sub Equiv Filter Topology Set
open Lines (leftHalf rightHalf)
variable {L : Lin} [Tensor L] {ι κ : Type} [Finite ι] [Finite κ] {k : SubField L} {g : Perm Site} {R : Set Site} {W Z : L.Sub ι}

theorem exists_turn {N : Lin} [Ranked N] {Θ : N.Sub (Unit ⊕ Unit)} (h : IsPacking Θ) : ∃ φ : Hom N N, ∀ {ι : Type} [Finite ι] (X : N.Sub ι), turn Θ X = φ X := by
  choose f m using fun y : N.M => h.auto.target fun _ => y
  have e x y : Sum.elim (fun _ => x) (fun _ => y) ∈ Θ ↔ x = f y () :=
    ⟨fun k => congrFun ((h.auto.eq_iff k (m y)).2 rfl) (), fun e => e ▸ m y⟩
  let θ : N.M →+ N.M := .mk' (f · ()) fun a b => ((e (f a () + f b ()) (a + b)).1 (Lin.Sub.Rel.add (R := Θ) (x := f a) (x' := f b) (m a) (m b))).symm
  have k {ι : Type} [Finite ι] (X : N.Sub ι) y : y ∈ turn Θ X ↔ (fun i => θ (y i)) ∈ X := by simp only [mem_turn, e, ← funext_iff]; simp [θ]
  have s : Function.Bijective θ := ⟨fun a b q => congrFun ((h.auto.eq_iff (m a) (m b)).1 (funext fun _ => q)) (), fun x =>
    let ⟨y, q⟩ := (h.auto.source fun _ => x).2 (by simp); ⟨y (), ((e ..).1 q).symm⟩⟩
  clear_value θ
  refine ⟨.mk' (turn Θ) (fun X Y => by ext; simp [k]) (fun f X => ?_) fun f X => by ext; simp [k, ← Mat.app_natural], fun _ => rfl⟩
  ext y; simp only [k, Lin.Sub.mem_map]; rw [s.2.comp_left.exists]
  simp [Function.comp_def, funext_iff, Mat.app_natural, s.1.eq_iff]

def exchanges (k : SubField L) (g : Perm Site) : Filter (L.Sub (Unit ⊕ Unit)) where
  sets := {P | ∃ (R : Set Site) (κ : Type) (_ : Finite κ) (X : L.Sub κ), ∃ ε > 0, R.Countable ∧ (∀ s ∈ R, g s = s) ∧ k X ∧
    ∀ Θ, On Rᶜ Θ → IsPacking Θ → dist (turn Θ X) (perm g X) < ε → Θ ∈ P}
  univ_sets := ⟨∅, Unit, inferInstance, ⊤, 1, one_pos, by simp, by simp, k.top, by simp⟩
  sets_of_superset := fun ⟨R, κ, i, X, ε, p, c, f, x, h⟩ l => ⟨R, κ, i, X, ε, p, c, f, x, fun Θ o q d => l (h Θ o q d)⟩
  inter_sets := by
    rintro P P' ⟨R, κ, _, X, ε, p, c, f, x, h⟩ ⟨R', κ', _, X', ε', p', c', f', x', h'⟩
    refine ⟨_, _, inferInstance, X.prod X', _, lt_min p p', c.union c', fun s m => m.elim (f s) (f' s), k.prod x x', fun Θ o q d => ?_⟩
    obtain ⟨φ, e⟩ := exists_turn q
    exact ⟨h Θ (On.mono o (by simp)) q (by simpa [e] using (dist_map_le .fst ..).trans_lt (lt_min_iff.1 d).1),
      h' Θ (On.mono o (by simp)) q (by simpa [e] using (dist_map_le .snd ..).trans_lt (lt_min_iff.1 d).2)⟩

theorem eventually_off (c : R.Countable) (f : ∀ s ∈ R, g s = s) : ∀ᶠ Θ in exchanges k g, On Rᶜ Θ ∧ IsPacking Θ :=
  ⟨R, Unit, inferInstance, ⊤, 1, one_pos, c, f, k.top, fun _ o p _ => ⟨o, p⟩⟩

theorem eventually_packing : ∀ᶠ Θ in exchanges k g, IsPacking Θ := (eventually_off countable_empty (by simp)).mono fun _ => And.right

theorem tendsto_turn (h : k W) : Tendsto (turn · W) (exchanges k g) (𝓝 (perm g W)) :=
  Metric.tendsto_nhds.2 fun ε p => ⟨∅, ι, ‹_›, W, ε, p, by simp, by simp, h, fun _ _ _ => id⟩

def rigid (k : SubField L) : SubField L :=
  have hom {g} := (eventually_packing (k := k) (g := g)).mono fun _ => exists_turn
  { Mem Z := ∀ π g : Perm Site, {s | g s ≠ s}.Countable → Tendsto (turn · (perm π Z)) (exchanges k g) (𝓝 (perm g (perm π Z)))
    top _ _ _ := tendsto_turn (k.perm_mem _ k.top)
    inf a b π g c := by
      simp only [Hom.map_inf]; exact ((a π g c).inf_nhds (b π g c)).congr' (hom.mono fun _ ⟨_, e⟩ => by simp [e])
    map {_ _ _ _ f _} a π g c := by
      simp only [Hom.map_map]; exact (((continuous_map f).tendsto _).comp (a π g c)).congr' (hom.mono fun _ ⟨_, e⟩ => by simp [e])
    comap {_ _ _ _ f _} a π g c := by
      simp only [Hom.map_comap]; exact (((continuous_comap f).tendsto _).comp (a π g c)).congr' (hom.mono fun _ ⟨_, e⟩ => by simp [e])
    perm_mem σ _ a π := by simpa only [perm_mul] using a (π * σ)
    closed ι _ := isClosed_of_closure_subset fun Z m π g c => Metric.tendsto_nhds.2 fun ε p => by
      obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 m (ε / 3) (by positivity)
      filter_upwards [Metric.tendsto_nhds.1 (y π g c) (ε / 3) (by positivity), eventually_packing] with Θ e q
      grw [dist_triangle4 _ (turn Θ (perm π Y)) (perm g (perm π Y))]
      simp only [dist_turn q, Emb.dist_eq, dist_comm Y]; linarith }

theorem le_rigid : k ≤ rigid k := fun _ _ _ h _ _ _ => tendsto_turn (k.perm_mem _ h)

theorem exists_countable_moved (g : Perm Site) (c : R.Countable) : ∃ σ : Perm Site, {s | σ s ≠ s}.Countable ∧ ∀ s ∈ R, σ s = g s := by
  classical
  let p s := ∃ t ∈ R, g.SameCycle t s
  let σ := g.subtypePerm (p := p) (by simp [p])
  refine ⟨.ofSubtype σ, (c.biUnion fun t _ => countable_range fun n : ℤ => (g ^ n) t).mono fun s m => ?_,
    fun s m => Perm.ofSubtype_apply_of_mem σ ⟨s, m, .rfl⟩⟩
  obtain ⟨t, r, e⟩ := not_not.1 (mt (Perm.ofSubtype_apply_of_not_mem σ) m)
  exact mem_biUnion r e

theorem rich_rigid_of_rich (h : k.Rich) : (rigid k).Rich := by
  refine ⟨h.1.mono le_rigid, fun g R r f ι _ Z z ε p => ?_⟩
  obtain ⟨S, s, o⟩ := exists_on Z
  obtain ⟨σ, c, e⟩ := exists_countable_moved g (s.union r)
  obtain ⟨T, κ, _, X, δ, q, t, f', x, near⟩ :=
    (eventually_off r fun s m => (e s (.inr m)).trans (f s m)).and (Metric.tendsto_nhds.1 (z 1 σ c) ε p)
  obtain ⟨Θ, m, a, b, d⟩ := h.swaps σ T t f' x δ q
  obtain ⟨a, d⟩ := near Θ a b d
  exact ⟨Θ, le_rigid m, a.1, b, by simpa only [perm_one, On.congr (On.inl o) e] using d⟩

theorem excess_le_excess_tens_add_dist_turn {Y T : L.Sub κ} {D Θ} (w : On Rᶜ W) (z : On Rᶜ Z) (y : On R Y) (t : On R T) (f : ∀ s ∈ R, g s = s) (o : On Rᶜ Θ)
    (p : IsPacking Θ) (l : D ≤ either Z Y) :
    (exc W Z + exc (turn Θ (W ⊓ Z)) (perm g Z)) * exc T Y ≤ exc (W.tens T) (D ⊔ Y.right ι) + dist (turn Θ D) (perm g D) := by
  have mul {X X' : L.Sub ι} (a : On Rᶜ X) (b : On Rᶜ X') : exc (X.tens T) (either X' Y) = _ := excess_tensor₂ a b (by simpa) (by simpa)
  rw [add_mul, ← mul w z, ← mul (X := turn Θ (W ⊓ Z)) ((On _).pack ((On _).packAlong o) ((On _).left ((On _).inf w z)))
    (by simpa only [g.image_compl, Site.image_of_fix f] using On.image z g)]
  have fix {X : L.Sub κ} (x : On R X) : turn Θ X = X := p.pack_left ⟨R, x, o⟩
  obtain ⟨φ, e⟩ : ∃ φ : Emb L L, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), turn Θ X = φ X :=
    let ⟨φ, e⟩ := exists_turn p; ⟨⟨φ, fun X => e X ▸ rk_turn p X⟩, e⟩
  simp only [e] at fix ⊢
  have a : exc (W.tens T) (either Z Y) + exc ((W ⊓ Z).tens T) (D ⊔ Y.right ι) ≤ exc (W.tens T) (D ⊔ Y.right ι) := by
    grw [show (W ⊓ Z).tens T ≤ W.tens T ⊓ either Z Y from
      le_inf (tens_mono inf_le_left le_rfl) (le_sup_of_le_left (inf_le_left.trans (left_mono inf_le_right)))]
    simp [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (sup_le l le_sup_right : D ⊔ Y.right ι ≤ either Z Y)]
  have b := φ.excess_hom_eq ((W ⊓ Z).tens T) (D ⊔ Y.right ι)
  rw [tens, φ.map_inf, φ.map_sup, φ.map_left, φ.map_right, φ.map_right, fix y, fix t, ← tens, ← tens] at b
  have c : perm g D ⊔ Y.right ι ≤ either (perm g Z) Y := sup_le (by simpa [either, On.fixed y f] using (perm g).mono l) le_sup_right
  linarith [excess_triangle₄ ((φ (W ⊓ Z)).tens T) (φ D ⊔ Y.right ι) (either (perm g Z) Y),
    ((excess_mono₃ le_rfl c).trans (excess_sup_right_le (φ D) ..)).trans (excess_le_dist₂ ..)]

theorem rigid_inf (w : k W) (h : ∀ ε > 0, ∃ (κ : Type) (_ : Finite κ) (Y T : L.Sub κ) (D : _), k D ∧ D ≤ either (fst Z) (snd Y) ∧
    exc ((fst W).tens (snd T)) (D ⊔ (snd Y).right ι) < (exc W Z + ε) * exc T Y) : rigid k (W ⊓ Z) := fun π g c => by
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨κ, _, Y, T, D, d, l, small⟩ := h (ε / 4) (by positivity)
  obtain ⟨S, s, ow, oz, oy, ot⟩ := Site.exists_large ((eventually_on W).and ((eventually_on Z).and ((eventually_on Y).and (eventually_on T))))
  have := s.to_subtype
  obtain ⟨u, inj, new⟩ := Site.exists_new S ((s.image π).union c)
  have ne (a b : S) : π a ≠ u b := fun e => new b (.inl ⟨a, a.2, e⟩)
  obtain ⟨σ, e⟩ := Site.exists_perm (α := S ⊕ S) (u := Sum.elim (leftHalf ·) (rightHalf ·)) (v := Sum.elim (π ·) u)
    (by rintro (a | a) (b | b) <;> simp [leftHalf, rightHalf, inj.eq_iff, ne, (ne _ _).symm, Subtype.ext_iff])
  have one {X : L.Sub ι} (o : On S X) : perm σ (fst X) = perm π X := ((isShift_perm σ).comp isShift_fst).eq o fun t m => (e (.inl ⟨t, m⟩)).symm
  have two {X : L.Sub κ} (o : On S X) : On (range u) (perm σ (snd X)) := by
    obtain ⟨τ, q⟩ := Site.exists_extend s rightHalf.injective.injOn
    rw [isShift_snd.eq o q]
    exact On.mono (On.image (On.image o τ) σ) (by rintro _ ⟨_, ⟨t, m, rfl⟩, rfl⟩; exact ⟨⟨t, m⟩, q t m ▸ (e (.inr ⟨t, m⟩)).symm⟩)
  have off {X : L.Sub ι} (o : On S X) : On (range u)ᶜ (perm π X) := On.mono (On.image o π) (by rintro _ m ⟨a, rfl⟩; exact new a (.inl m))
  have f : ∀ t ∈ range u, g t = t := forall_mem_range.2 fun a => not_not.1 fun m => new a (.inr m)
  filter_upwards [eventually_off (countable_range u) f, Metric.tendsto_nhds.1 (tendsto_turn (k.perm_mem σ d)) _ (sub_pos.2 small),
    Metric.tendsto_nhds.1 (tendsto_turn (k.perm_mem π w)) (ε / 4) (by positivity)] with Θ ⟨o, q⟩ a b
  have key := excess_le_excess_tens_add_dist_turn (D := perm σ D) (off ow) (off oz) (two oy) (two ot) f o q (by simpa [either, one oz] using (perm σ).mono l)
  have same := (perm σ).excess_hom_eq ((fst W).tens (snd T)) (D ⊔ (snd Y).right ι)
  rw [perm_tens, one ow, Hom.map_sup, Lax.map_right] at same
  simp only [Emb.excess_hom_eq, same, ← Hom.map_inf] at key
  replace key := lt_of_mul_lt_mul_right (key.trans_lt (lt_sub_iff_add_lt'.1 a)) (exc_nonneg ..)
  have m : turn Θ (perm π (W ⊓ Z)) ≤ turn Θ (perm π W) := pack_mono (left_mono ((perm π).mono inf_le_left))
  have := excess_inf_le₂ (turn Θ (perm π (W ⊓ Z))) (perm g (perm π W)) (perm g (perm π Z))
  simp only [← Hom.map_inf] at this
  rw [dist_eq_two_mul_excess, rk_turn q, (perm g).rk_eq]
  linarith [((excess_mono₃ m le_rfl).trans (excess_le_dist₂ ..)).trans_lt b]

end GaussianFoundations.NewPoints
