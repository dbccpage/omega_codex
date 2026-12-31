import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.LocalValuation
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.Reading
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.TestAtPlace

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Equiv Topology RankTwoForms.Integers
open Filter (Tendsto atTop)
open Maass.Reduction.ValuationRanks.Valuations (Numbers ord)

section
variable {I α : Type} {l : Filter I}

def seqs (l : Filter I) : Filter (ℕ → I) := .countableGenerate ((fun t => {u | ∀ᶠ n in atTop, u n ∈ t}) '' l.sets)

instance : CountableInterFilter (seqs l) := inferInstanceAs (CountableInterFilter (.countableGenerate _))

theorem eventually_seqs {p : I → Prop} (h : ∀ᶠ i in l, p i) : ∀ᶠ u in seqs l, ∀ᶠ n in atTop, p (u n) := Filter.CountableGenerateSets.basic ⟨_, h, rfl⟩

theorem tendsto_seqs {f : I → α} {k : Filter α} [k.IsCountablyGenerated] (h : Tendsto f l k) : ∀ᶠ u in seqs l, Tendsto (fun n => f (u n)) atTop k := by
  obtain ⟨s, b⟩ := k.exists_antitone_basis
  exact (eventually_countable_forall.2 fun n => eventually_seqs (h.eventually_mem (b.mem n))).mono fun _ h => b.1.tendsto_right_iff.2 fun n _ => h n

theorem exists_seq [l.NeBot] {p : (ℕ → I) → Prop} (h : ∀ᶠ u in seqs l, p u) : ∃ u, p u := by
  obtain ⟨S, m, c, h⟩ := Filter.mem_countableGenerate_iff.1 h
  have := c.to_subtype
  choose t m e using fun s : S => m s.2
  have : (⨅ s, Filter.principal (t s)).NeBot := .mono ‹l.NeBot› (le_iInf fun s => Filter.le_principal_iff.2 (m s))
  obtain ⟨u, k⟩ := (⨅ s, Filter.principal (t s)).exists_seq_tendsto
  exact ⟨u, h fun s m => (e ⟨s, m⟩).le (Filter.tendsto_principal.1 (Filter.tendsto_iInf.1 k _))⟩

end

variable {L Ω : Lin} [World L] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {ρ : LayerReading L Ω} {T : Set Site} {Y : Ω.Sub ι} {Z : ρ.I → L.Sub ι} {θ : ℝ}

theorem between (h : ρ.Rel Y Z) (i) : (ρ.layer i).N.pow ι ≤ Z i ∧ Z i ≤ (ρ.layer i).M.pow ι :=
  ρ.cut_eq h i ▸ ⟨le_sup_right, sup_le inf_le_right (pow_mono (ρ.layer i).lt.le)⟩

variable (ρ) in
structure Spare (T : Set Site) : Prop where
  countable : T.Countable
  infinite : T.Infinite
  disjoint : Disjoint ρ.sites T

theorem Spare.exists_off (s : Spare ρ T) (h : ρ.Rel Y Z) (o : On (ρ.sites ∪ T)ᶜ Y) :
    ∃ g : Perm Site, (∀ t ∈ ρ.sites, g t = t) ∧ (ρ.Rel Y fun i => perm g (Z i)) ∧ ∀ i, On Tᶜ (perm g (Z i)) := by
  obtain ⟨S, l, c, o⟩ := On.exists_countable o
  obtain ⟨U, u, z⟩ := exists_on_family Z
  obtain ⟨g, f, d⟩ := exists_copy (ρ.countable.union c) (u.mono sdiff_le) s.countable (disjoint_sdiff_self_right (y := U))
  have k t (m : t ∈ ρ.sites) := f t (.inl m)
  exact ⟨g, k, On.fixed o (fun t m => f t (.inr m)) ▸ ρ.perm k h,
    fun i => On.compl (On.copy (On.mono (z i) (by grind)) f) (.union_right (s.disjoint.symm.union_right (by grind)) d)⟩

variable [Sheaves L] [Places L]

variable (ρ T) in
structure Limiting where
  u : ℕ → ρ.I
  V : L.Div
  v : L.Place
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  k : Lin
  [tensor : Tensor k]
  [valued : ValuedField k]
  d : Galois.Point L k
  test_eq {ι κ : Type} [Finite ι] [Finite κ] {θ : ℝ} (f : Mat ι κ) (X) : 0 < θ → test θ f (d X) = testAt V v θ f X
  c (i) : Cancel ρ.sites (d (ρ.layer i).N) (d (ρ.layer i).M)
  integral (i) : IntegralCancel (c i)
  new (i) : (c i).new ⊆ T
  A : ValuedLimit 𝒰 (fun _ => k) fun _ => Tests.of k

attribute [instance] Limiting.tensor Limiting.valued

theorem Spare.exists_limiting [HasCopies L] (s : Spare ρ T) (u) {V : L.Div} (N : Numbers V) {v} (p : 0 < ord V v) {𝒰 : Ultrafilter ℕ} (le : (𝒰 : Filter ℕ) ≤ atTop) :
    ∃ w : Limiting ρ T, w.u = u ∧ w.V = V ∧ w.v = v ∧ w.𝒰 = 𝒰 := by
  have : Unbounded (𝒰 : Filter ℕ) := ⟨id, le⟩
  obtain ⟨B, -⟩ := ValuedLimits.of_places 𝒰 (fun _ => L) (fun _ => N) (fun _ => v) (θ := fun _ => 1) (.of_forall fun _ => ⟨p, one_pos⟩)
  obtain ⟨A, -⟩ := exists_valuedLimit 𝒰 fun _ => B.K
  choose c i new using fun i => exists_integralCancel_in (E' := B.diagPoint (ρ.layer i).N) (E := B.diagPoint (ρ.layer i).M)
    ((B.diagPoint.mono (ρ.layer i).lt.le).lt_of_ne fun e => (ρ.layer i).lt.ne (eq_of_le_of_rk_le (ρ.layer i).lt.le (by simpa using congr(rk $e).ge)))
    ρ.countable (B.diagPoint.on (ρ.on_N i)) (B.diagPoint.on (ρ.on_M i)) (A := T) fun U u d =>
      (exists_perm_into ρ.countable u s.infinite s.disjoint).imp fun _ h => ⟨h.1, by grind⟩
  exact ⟨⟨u, V, v, 𝒰, le, B.K, B.diagPoint, fun f X p => (tendsto_nhds_unique (B.tendsto_test f (fun _ => X) p) tendsto_const_nhds).trans (by rw [mul_one]),
    c, i, new, A⟩, rfl, rfl, rfl, rfl⟩

namespace Limiting
variable (w : Limiting ρ T)

def lim (Z : ρ.I → L.Sub ι) : w.A.K.Sub ι := w.A.lim fun n => (w.c (w.u n)).down (w.d (Z (w.u n)))

def world : Galois.Point L w.A.K := w.A.diagPoint.comp w.d

theorem test_eq_testAt (f : Mat ι κ) (X) (p : 0 < θ) : test θ f (w.world X) = testAt w.V w.v θ f X :=
  (tendsto_nhds_unique (w.A.tendsto_test f (fun _ => w.d X) p) tendsto_const_nhds).trans (w.test_eq f X p)

theorem fits (h : ρ.Rel Y Z) (o : ∀ i, On Tᶜ (Z i)) (i) :
    On (w.c i).newᶜ (w.d (Z i)) ∧ (w.d (ρ.layer i).N).pow ι ≤ w.d (Z i) ∧ w.d (Z i) ≤ (w.d (ρ.layer i).M).pow ι :=
  ⟨w.d.on (On.mono (o i) (Set.compl_subset_compl.2 (w.new i))), by simpa using w.d.mono (between h i).1, by simpa using w.d.mono (between h i).2⟩

theorem tendsto_test (h : ρ.Rel Y Z) (o : ∀ i, On Tᶜ (Z i)) (f : Mat ι κ) (p : 0 < θ) :
    Tendsto (fun n => (ρ.layer (w.u n)).test w.V w.v θ f (Z (w.u n))) w.𝒰 (𝓝 (test θ f (w.lim Z))) := (w.A.tendsto_test f _ p).congr fun n => by
  obtain ⟨a, b, c⟩ := w.fits h o (w.u n)
  refine ((w.integral _).test_down a b c f p).trans ?_
  rw [Layer.test, ρ.cut_eq h, ← w.test_eq _ _ p, test_eq_rk _ _ p]
  simp [map_prod_comp_add, exc, Layer.size]

end Limiting

variable (ρ T) in
abbrev late : Filter (Limiting ρ T) := (seqs ρ.l).comap (·.u)

theorem rk_lim (h : ρ.Rel Y Z) (o : ∀ i, On Tᶜ (Z i)) : ∀ᶠ w in late ρ T, rk (w.lim Z) = rk Y :=
  ((tendsto_seqs (ρ.tendsto_rank h)).comap _).mono fun w t => w.A.rk_lim_eq ((t.mono_left w.le).congr fun n => by
    obtain ⟨a, b, c⟩ := w.fits h o (w.u n)
    rw [Cancel.rk_down_of_le _ a b c, Layer.rank, ρ.cut_eq h]; simp [Layer.size])

theorem lim_le_comap {Y' : Ω.Sub κ} {Z'} {f : Mat ι κ} (d : Disjoint ρ.sites T) (h : ρ.Rel Y Z) (o : ∀ i, On Tᶜ (Z i)) (h' : ρ.Rel Y' Z') (o' : ∀ i, On Tᶜ (Z' i))
    (l : Y ≤ Y'.comap f) : ∀ᶠ w in late ρ T, w.lim Z ≤ (w.lim Z').comap f := by
  filter_upwards [rk_lim h o, rk_lim (T := T) (ρ.inf h (ρ.comap f h')) fun i => by
    have := On.compl (ρ.on_M i) d.symm; have := On.compl (ρ.on_N i) d.symm; unfold Layer.cut; in_class] with w p q
  rw [inf_eq_left.2 l, ← p] at q
  rw [← eq_of_le_of_rk_le (w.A.lim_le_lim fun _ => Cancel.down_mono _ (w.d.mono inf_le_left)) q.ge]
  refine w.A.lim_le_comap (.of_forall fun n => ?_)
  rw [← Cancel.down_comap _ (w.fits h' o' _).2.1]
  exact Cancel.down_mono _ (w.d.le_comap (inf_le_right.trans (sup_le inf_le_left ((pow_le_comap _ f).trans (comap_mono f (between h' _).1)))))

variable (ρ T) in
def rep (Y : Ω.Sub ι) : ρ.I → L.Sub ι := Classical.epsilon fun Z => ρ.Rel Y Z ∧ ∀ i, On Tᶜ (Z i)

variable (ρ T) in
def read : Class Ω :=
  On (ρ.sites ∪ T)ᶜ ⊓ ⟨fun Y => ∃ Z, ρ.Rel Y Z, ⟨_, ρ.top⟩, fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, ρ.inf h k⟩, fun ⟨_, h⟩ => ⟨_, ρ.map _ h⟩, fun ⟨_, h⟩ => ⟨_, ρ.comap _ h⟩⟩

namespace Spare
variable (s : Spare ρ T)
include s

omit [Sheaves L] [Places L] in
theorem rep_spec : read ρ T Y → ρ.Rel Y (rep ρ T Y) ∧ ∀ i, On Tᶜ (rep ρ T Y i) :=
  fun ⟨o, _, h⟩ => let ⟨_, _, h⟩ := s.exists_off h o; Classical.epsilon_spec (p := fun Z => ρ.Rel Y Z ∧ ∀ i, On Tᶜ (Z i)) ⟨_, h⟩

theorem lim_rep (y : On (ρ.sites ∪ T)ᶜ Y) (h : ρ.Rel Y Z) (o : ∀ i, On Tᶜ (Z i)) : ∀ᶠ w in late ρ T, w.lim (rep ρ T Y) = w.lim Z := by
  obtain ⟨h', o'⟩ := s.rep_spec ⟨y, _, h⟩
  filter_upwards [lim_le_comap (f := 1) s.disjoint h o h' o' (by simp), rk_lim h o, rk_lim h' o'] with w l p q
  exact (eq_of_le_of_rk_le (by simpa using l) (by rw [p, q])).symm

abbrev actions : Actions Ω (ρ.sites ∪ T) where
  W := Limiting ρ T
  l := late ρ T
  K w := w.A.K
  P := read ρ T
  x w _ _ Y := w.lim (rep ρ T Y)
  countable := ρ.countable.union s.countable
  infinite := s.infinite.mono Set.subset_union_right
  off _ _ _ := And.left
  perm_mem {_ _ _ g} f := fun ⟨o, _, h⟩ => ⟨by simpa only [g.image_compl, Site.image_of_fix f] using On.image o g, _, ρ.perm (fun t m => f t (.inl m)) h⟩
  rk_eq m := rk_lim (s.rep_spec m).1 (s.rep_spec m).2
  le_comap m n := lim_le_comap s.disjoint (s.rep_spec m).1 (s.rep_spec m).2 (s.rep_spec n).1 (s.rep_spec n).2
  map_perm {_ _ Y g} f m := by
    obtain ⟨h, o⟩ := s.rep_spec m
    refine (s.lim_rep (by simpa only [g.image_compl, Site.image_of_fix f] using On.image m.1 g) (ρ.perm (fun t m => f t (.inl m)) h) fun i => by
      simpa only [g.image_compl, Site.image_of_fix fun t m => f t (.inr m)] using On.image (o i) g).mono fun w e => e.trans ?_
    rw [Limiting.lim, Limiting.lim, ← w.A.lim_perm]; congr 1; ext1 n
    rw [Cancel.perm_down _ fun t m => f t (m.imp_right (w.new _ ·)), w.d.map_perm]
  exists_on Y := by
    obtain ⟨U, u, o⟩ := exists_on_family (rep ρ T Y)
    exact ⟨U, u, fun w => w.A.on_lim (.of_forall fun n => On.mono (Cancel.on_down _ (w.d.on (o _))) (by grw [w.new]))⟩

theorem tendsto_test (y : On (ρ.sites ∪ T)ᶜ Y) (h : ρ.Rel Y Z) (f : Mat ι κ) : ∀ᶠ w in late ρ T, ∀ θ > 0,
    Tendsto (fun n => (ρ.layer (w.u n)).test w.V w.v θ f (Z (w.u n))) w.𝒰 (𝓝 (test θ f (w.lim (rep ρ T Y)))) := by
  obtain ⟨g, k, h', o⟩ := s.exists_off h y
  refine (s.lim_rep y h' o).mono fun w e θ p => e ▸ (w.tendsto_test h' o f p).congr fun n => ?_
  rw [Layer.test, Layer.test, ρ.cut_eq h', ρ.cut_eq h]; congr 2
  conv_rhs => rw [← testAt_perm (g := g), Lax.map_prod, Lax.map_pow, On.fixed (ρ.on_N _) k]

theorem lim_eq_of_actsAsBaseSubspace {X : L.Sub ι} (y : On (ρ.sites ∪ T)ᶜ Y) (x : On (ρ.sites ∪ T)ᶜ X) (h : ρ.ActsAsBaseSubspace Y X) : ∀ᶠ w in late ρ T, w.lim (rep ρ T Y) = w.world X := by
  refine (s.lim_rep y h.2 fun i => ?_).mono fun w e => e.trans (congrArg w.A.lim (funext fun n => ?_))
  · have := On.compl (ρ.on_M i) s.disjoint.symm; have := On.compl (ρ.on_N i) s.disjoint.symm
    have : On Tᶜ X := On.mono x (by grind)
    unfold Layer.cut; in_class
  · dsimp only
    rw [Layer.cut, sup_comm, w.d.map_layer_pow (On.indep_compl (ρ.on_M _) h.1).symm (On.indep_compl (ρ.on_N _) h.1).symm (ρ.layer _).lt.le, sup_comm,
      Cancel.down_sup_kernel, Cancel.down_inf_source]
    exact Cancel.down_off _ (w.d.on (On.mono x (by grw [w.new])))

end Spare
end RankTwoForms.Eigen
