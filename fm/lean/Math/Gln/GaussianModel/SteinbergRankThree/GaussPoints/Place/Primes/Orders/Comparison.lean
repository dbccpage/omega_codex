import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.Orders.Defs

noncomputable section
namespace SteinbergRankThree.Gauss.Primes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Sheaf Lin.Sub Maass Maass.Remote Filter Topology MeasureTheory
open GaussianFoundations.Motives (RegularPlace)
open Maass.Reduction.ValuationRanks.Valuations

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {v : L.Place} {a b : ℝ}
  {f : Mat ι κ} {g : Mat μ κ} {X : L.Sub ι} {Y : L.Sub μ}

theorem rkAt_le_of (m : Mat μ ι) (h : ∀ u ∈ Y, m.app u ∈ X ∧ f.app (m.app u) = g.app u) : rkAt v a g Y ≤ rkAt v a f X := by
  refine (rkAt_mono v g le_rfl (X' := X.comap m ⊓ ker (f.comp m - g)) fun u k => by simpa [sub_eq_zero] using h u k).trans ?_
  clear h; induction X using Integers.isBundle_induction with | c => apply isClosed_le <;> fun_prop | h X x
  rw [rkAt_eq _ _ _ x, rkAt_eq _ _ _ (by in_class), sheaf_inf (by in_class) (by in_class), sheaf_comap _ x, sheaf_ker]
  exact sub_le_sub_left (tail_anti (by rintro _ ⟨u, k, rfl⟩; exact ⟨_, k.1, by simpa [sub_eq_zero] using (mem_inf.1 k).2⟩) ..) _

theorem rkAt_comp_le (f : Mat ι κ) {g : Mat μ ι} {G X} (l : G.map g ≤ X) : rkAt v a (f.comp g) G ≤ rkAt v a f X :=
  rkAt_le_of g fun u m => ⟨l ⟨u, m, rfl⟩, by simp⟩

variable (v a f X) in
theorem tendsto_rkAt_right : Tendsto (rkAt v · f X) (𝓝[>] a) (𝓝 (rkAt v a f X)) :=
  ((continuousWithinAt_tailOf f X v a).mono Set.Ioi_subset_Ici_self).tendsto.const_sub _

private theorem integrable : IntervalIntegrable (rkAt v · f X) volume a b := (monotone_rkAt ..).intervalIntegrable

@[fun_prop] private theorem continuous_integral : Continuous fun X => ∫ b in 0..a, rkAt v b f X :=
  intervalIntegral.continuous_of_dominated_interval (bound := fun _ => Nat.card κ) (fun _ => (monotone_rkAt ..).measurable.aestronglyMeasurable)
    (fun _ => .of_forall fun _ _ => (abs_of_nonneg (by simp)).trans_le (rkAt_le_card ..)) (by simp) (.of_forall fun _ _ => by fun_prop)

private theorem integral_le (p : 0 ≤ a) (f : Mat ι κ) (g : Mat μ ι) (G) :
    (∫ b in 0..a, rkAt v b f (G.map g)) + ∫ b in 0..a, rkAt v b g G ≤ (∫ b in 0..a, rkAt v b (f.comp g) G) + a * rk (G.map g) := by
  induction G using Integers.isBundle_induction with
  | c => exact isClosed_le ((continuous_integral.comp (by fun_prop)).add continuous_integral) (continuous_integral.add (by fun_prop))
  | h G x =>
    have := lenTo_map_le f (show (sheaf G).map g ≤ sheaf (G.map g) from (le_sheaf_iff (Bdl.map x)).2 (by simp [x])) v a
    have e : lenTo (sheaf (G.map g)) v a = a * rk (G.map g) := by simp [lenTo, tail_sheaf, sheafCorank, sat_sheaf (Bdl.map (f := g) x), p]
    rw [e, Lin.Sub.map_map] at this; unfold lenTo at this
    simp only [rkAt_eq _ _ _ x, rkAt_eq _ _ _ (Bdl.map x), intervalIntegral.integral_of_le p]; linarith

theorem rkAt_map_le (p : 0 ≤ a) (f : Mat ι κ) {g : Mat μ ι} {G} (l : rk (G.map g) ≤ rk ((val v G).map g)) : rkAt v a f (G.map g) ≤ rkAt v a (f.comp g) G :=
  ge_of_tendsto (tendsto_rkAt_right ..) <| eventually_nhdsWithin_of_forall fun b (q : a < b) => by
    have h := integral_le (v := v) (p.trans q.le) f g G
    have x := intervalIntegral.integral_mono_on (p.trans q.le) (by simp) integrable fun c _ => l.trans (rk_val_le_rkAt v c g G)
    have y := intervalIntegral.integral_mono_on p integrable integrable fun c _ => rkAt_comp_le (v := v) (a := c) f (le_refl (G.map g))
    have z := intervalIntegral.integral_mono_on q.le (by simp) integrable fun c m => monotone_rkAt v f (G.map g) m.1
    have w := intervalIntegral.integral_mono_on q.le integrable (by simp) fun c m => monotone_rkAt v (f.comp g) G m.2
    simp only [intervalIntegral.integral_const, smul_eq_mul] at x z w
    rw [← intervalIntegral.integral_interval_sub_left (a := 0) integrable integrable] at z w
    exact le_of_mul_le_mul_left (by linarith) (sub_pos.2 q)

variable (κ) in
def repeated (g : Mat μ Unit) : Mat (κ × μ) κ := (Mat.pull (·, ())).comp (g.right κ)

theorem rkAt_repeated (g : Mat μ Unit) (Y) : rkAt v a (repeated κ g) (Y.right κ) = Nat.card κ * rkAt v a g Y := by
  induction Y using Integers.isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h Y y
  have := tail_sup_pow (I := (sheaf Y).map g) (F := (⊥ : L.Sheaf κ)) (by apart) v a
  rw [rkAt_eq _ _ _ y, rkAt_eq _ _ _ (by in_class), sheaf_right y, show ((sheaf Y).right κ).map (repeated κ g) = ((sheaf Y).map g).pow κ from ?_]
  · simp only [bot_sup_eq] at this; simp [this, mul_sub]
  ext u; simp only [mem_map, mem_pow, mem_right]
  exact ⟨by rintro ⟨x, m, rfl⟩ i; exact ⟨_, mem_right.1 m i, by ext; simp [repeated]⟩,
    fun h => by choose x m e using h; exact ⟨fun p => x p.1 p.2, mem_right.2 m, by ext; simp [repeated, e]⟩⟩

variable [HasCopies L]

theorem nakayama (p : 0 ≤ a) (f : Mat ι κ) {g : Mat μ ι} {G X} (l : G.map g ≤ X) :
    rkAt v a f X ≤ rkAt v a (f.comp g) G + (rk X - rk ((val v G).map g)) := by
  obtain ⟨Q, q, h⟩ := exists_complements v Set.countable_empty
  obtain ⟨C, -, -, c⟩ := h (Y := val v G ⊓ ker g) (Q.inf (q (by simp)) (Q.comap Q.bot))
  have z : val v (G ⊓ C) ⊓ ker g = ⊥ := le_bot_iff.1 (c.1 (inf_le_inf_right _ ((val v).mono inf_le_left)) (inf_le_left.trans ((val v).mono inf_le_right)))
  have e := rk_exact g (val v (G ⊓ C)); rw [z, rk_bot, zero_add, Spec.rk_eq] at e
  have x := rkAt_map_le (v := v) p f ((rk_map_le g (G ⊓ C)).trans e.ge)
  have y := rkAt_le_add_excess v a f X ((G ⊓ C).map g)
  rw [exc, sup_eq_left.2 ((Lin.Sub.map_mono _ inf_le_left).trans l)] at y
  have s := rk_sup_add_inf (val v G ⊓ ker g) (val v C); rw [c.sup_eq_top, c.inf_eq_bot, rk_top, rk_bot, Spec.rk_eq] at s
  linarith [rkAt_mono v (f.comp g) (le_refl a) (inf_le_left : G ⊓ C ≤ G), rk_exact g (val v G), (val v).rk_eq G, rk_sup_add_inf G C, rk_le_card (G ⊔ C),
    (rk_val_le_rkAt v a g (G ⊓ C)).trans (rkAt_le_rk ..)]

theorem rkAt_le_of_rel (p : 0 ≤ a) (G : L.Sub (ι ⊕ μ)) (h : ∀ u w, G.Rel u w → u ∈ X ∧ w ∈ Y ∧ g.app w = f.app u) :
    rkAt v a f X ≤ rkAt v a g Y + (rk X - rk ((val v G).map .fst)) ∧ rkAt v a g Y ≤ rkAt v a f X + (rk Y - rk ((val v G).map .snd)) := by
  replace h (u) (m : u ∈ G) := h _ _ (mem_iff_rel.1 m)
  constructor
  · grw [nakayama p f (G := G) (g := .fst) (X := X) (map_le_iff.2 fun u m => by simpa using (h u m).1),
      rkAt_le_of (f := g) (X := Y) (g := f.comp .fst) .snd fun u m => by simpa using (h u m).2]
  · grw [nakayama p g (G := G) (g := .snd) (X := Y) (map_le_iff.2 fun u m => by simpa using (h u m).2.1),
      rkAt_le_of (f := f) (X := X) (g := g.comp .snd) .fst fun u m => by simpa using And.intro (h u m).1 (h u m).2.2.symm]

theorem rkAt_le_of_map (p : 0 ≤ a) {e : L.Map ι μ} (i : pol (val v) e ≤ 0) (h : ∀ u ∈ X, e u ∈ Y ∧ g.app (e u) = f.app u) : rkAt v a f X ≤ rkAt v a g Y := by
  have x := (rkAt_le_of_rel (v := v) (f := f) (g := g) (X := X) (Y := Y) p (X.comap .fst ⊓ e.graph) (by simp +contextual [← @eq_comm _ (e _), h])).1
  have y : rk (poles (val v) (X.comap .fst ⊓ e.graph)) ≤ 0 := (rk_mono (Lin.Sub.comap_mono _ ((val v).mono inf_le_right))).trans i
  rw [rk_poles, PSpec.rk_comap_fst_inf] at y; simp at y; linarith

theorem rkAt_compare (p : 0 ≤ a) (τ : Aut L) (f : Mat ι κ) (X) : let G := X.comap .fst ⊓ ((diag κ τ⁻¹.1).comp (.ofMat f)).graph
    rkAt v a f X ≤ rk (poles (val v) G) + Nat.card κ * rkAt v a .snd τ.1.graph ∧
      rk ((val v G).map .snd) ≤ rkAt v a f X + Nat.card κ * (1 - rkAt v a .snd τ.1.graph) := by
  intro G
  have e : rkAt v a .snd (diag κ τ.1).graph = Nat.card κ * rkAt v a .snd τ.1.graph := by
    rw [← rkAt_repeated]
    refine (rkAt_le_of (.pull fun p => p.2.elim (fun _ => .inl p.1) fun _ => .inr p.1) ?_).antisymm (rkAt_le_of (.pull (Sum.elim (·, .inl ()) (·, .inr ()))) ?_) <;>
      simp +contextual [repeated, Lin.Map.mem_graph, diag_apply, funext_iff, Unique.forall_iff]
  let m : Mat (ι ⊕ κ) (κ ⊕ κ) := .pair .snd (f.comp .fst)
  have h (u) (k : u ∈ G) : m.app u ∈ (diag κ τ.1).graph := by
    have this (w) : diag κ τ.1 (diag κ τ⁻¹.1 w) = w := by rw [← Lin.Map.mul_apply, ← map_mul, τ.mul_inv]; simp
    simp [m, Lin.Map.mem_graph, ← Lin.Map.mem_graph.1 (mem_inf.1 k).2, this]
  have x := nakayama (v := v) p f (g := .fst) (G := G) (X := X) (map_le_iff.2 inf_le_left)
  have y := nakayama (v := v) p .snd (g := m) (G := G) (X := (diag κ τ.1).graph) (map_le_iff.2 h)
  have s := rkAt_le_of (v := v) (a := a) (g := f.comp .fst) (f := .snd) m fun u k => ⟨h u k, by simp [m]⟩
  have t := rkAt_le_of (v := v) (a := a) (g := .comp .snd m) (f := f) (Y := G) (X := X) .fst fun u k => ⟨k.1, by simp [m]⟩
  have w := rk_map_le .fst ((val v G).map m)
  rw [Lin.Sub.map_map, show Mat.comp .fst m = .snd by ext; simp [m]] at w
  rw [rk_poles, show rk G = rk X by unfold G; rw [PSpec.rk_comap_fst_inf]; simp]; rw [Lin.Map.rk_graph] at y
  constructor <;> linarith

theorem rkAt_le_poles (_ : RegularPlace v) (p : 0 ≤ a) (τ : Aut L) (f : Mat ι κ) (X) :
    rkAt v a f X ≤ rk (poles (val v) (X.comap .fst ⊓ ((diag κ τ⁻¹.1).comp (.ofMat f)).graph)) + Nat.card κ * rkAt v a .snd τ.1.graph := (rkAt_compare p τ f X).1

theorem le_rkAt_add (_ : RegularPlace v) (p : 0 ≤ a) (τ : Aut L) (f : Mat ι κ) (X) :
    rk ((val v (X.comap .fst ⊓ ((diag κ τ⁻¹.1).comp (.ofMat f)).graph)).map .snd) ≤ rkAt v a f X + Nat.card κ * (1 - rkAt v a .snd τ.1.graph) := (rkAt_compare p τ f X).2

theorem rkAt_le_comp (_ : RegularPlace v) (p : 0 ≤ a) (f : Mat ι κ) {g : Mat μ ι} {G X} (l : G.map g ≤ X) :
    rkAt v a f X ≤ rkAt v a (f.comp g) G + (rk X - rk ((val v G).map g)) := nakayama p f l

end SteinbergRankThree.Gauss.Primes
