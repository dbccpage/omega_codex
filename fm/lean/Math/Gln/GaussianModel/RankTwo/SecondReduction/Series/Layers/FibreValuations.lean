import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.CountableFamilies
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.CommutingClasses
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.IntegralOperators
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.FieldOfFamily
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.BoundedHeights
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.LimitsOfConstants
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.SharedEmbeddings
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.AlmostAllPlaces
import Gln.GaussianModel.RankTwo.Square.Margins.Main

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations hiding red
open GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Square Planes Set
open Gauss (off Shared off_perm)
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  (Φ : HugePrime Q W) {S T : Set Site}

theorem exists_consts : ∃ k : SubField Φ.Star.Res, k.Rich ∧ (Maass.old Φ.consts).fibres ≤ Maass.old k ∧
    ∀ {s : Stage Q} {z} (o : s.Zoom z) (p) ⦃ι : Type⦄ [Finite ι] ⦃Y : Φ.Star.Res.Sub ι⦄, k Y → On s.sitesᶜ Y → (o.reading Φ p).Bounded Y := by
  let σ : PartialFieldEmb Φ.consts Φ.Star.Res := (red.toPPoint Φ.consts).toPartialFieldEmb fun _ _ _ _ x y => by
    simp [← Φ.red_sup_consts x y]
  refine ⟨_, Φ.rich_constants₂.range σ, SubField.fibres_le.2 fun ι _ X x =>
    Φ.rich_constants₂.value_mem_overfield (y := red.toPPoint ⊤) (σ := σ) ⟨le_top, fun _ => rfl⟩ (fun _ _ X x => ⟨X, x, rfl⟩) trivial x, ?_⟩
  rintro s z o p ι _ _ ⟨X, x, rfl⟩ y
  obtain ⟨C, n, rfl⟩ := Φ.consts_iff.1 x
  obtain ⟨U, l, u, y⟩ := On.exists_countable y
  obtain ⟨g, e, off⟩ := exists_freshPerm u (eventually_countable_forall.2 fun i => eventually_on_off U s.countable (C i))
  rw [union_eq_right.2 l] at off
  have := o.bounded_red_lim_baseSubspace Φ p off fun i => neutral_iff_le.1 ((neutral_perm g).2 (n i))
  simp only [baseSubspace_perm, ValuedLimit.lim_perm, red.map_perm] at this
  exact On.fixed y e ▸ this

variable {K : Lin} [Tensor K] [ValuedField K] {F N : SubField K} {J O : Type} [Countable J] [Countable O] {s t : J → Type} {o : O → Type}
  [∀ j, Finite (s j)] [∀ j, Finite (t j)] [∀ a, Finite (o a)]

variable (Q W) in
def _root_.RankTwoForms.Integers.usedOver (P : Set RayPrime) : Set (PrimePlace L) := {x | x.1 ∈ P ∧ 0 < Q.unit x ∧ 0 < ord (Planes.power W x.1 1) x.2}

variable {Φ} (φ : Ratios → Shared Φ.Star S N) (v : ∀ u, (φ u).IsValued)

structure Becomes (T : Set Site) (P : Set RayPrime) {ι κ : Type} [Finite ι] [Finite κ] (G : K.Res.Sub (ι ⊕ κ)) : Prop where
  nonempty : P.Nonempty
  mem : (off S N).fibres G
  finitary : finitary G
  integral (u) : ∃ a : Φ.Star.Map ι κ, (v u).res G = red a.graph ∧ ∀ p ∈ P, Φ.IntegralOn T p a

set_option maxHeartbeats 400000 in
theorem exists_valuations_of_reached [Φ.Generates] (c : S.Countable) (c' : T.Countable) (part : IsPart F) (le : F ≤ N) {P : Ratios → Class Φ.Star}
    (com : ∀ u, Commuting S (P u)) (range : ∀ u ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, off S N X → P u (φ u X))
    (reach : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, off S F X → Φ.Reached P (φ · X))
    {G : ∀ j, K.Res.Sub (s j ⊕ t j)} {Ps : J → _} (hG : ∀ j, Becomes φ v T (Ps j) (G j)) {X : ∀ a, L.Sub (o a)} {X' : ∀ a, K.Sub (o a)}
    (hX : ∀ a, Bdl (X a) ∧ On Sᶜ (X a) ∧ off S F (X' a) ∧ ∀ u, φ u (X' a) = Φ.diag (Φ.old (X a))) :
    ∃ V : Valuations W F.fibres G fun j => usedOver Q W (Ps j), ∀ x h, Eigen.OverPlace W G X (fun a => red (X' a)) x (V.point x h) := by
  obtain ⟨I, _, n, A, a, gen⟩ : ∃ (I : Type) (_ : Countable I) (n : I → ℕ) (A : ∀ i, K.Sub (Fin (n i))),
      (∀ i, off S F (A i) ∧ finitary (A i)) ∧ F.fibres ≤ .gen fun i => red (A i) := by
    obtain ⟨I, _, n, A, a, gen⟩ := part.exists_fibres
    choose g o using fun i => exists_on_compl c (A i)
    refine ⟨I, ‹_›, n, _, fun i => ⟨⟨F.perm_mem _ (a i).1, o i⟩, finitary_perm _ (a i).2⟩, gen.trans_le (SubField.gen_le.2 fun i => ?_)⟩
    simpa [red.map_perm] using SubField.perm_mem _ (g i)⁻¹ (SubField.gen_self (fun i => red (perm (g i) (A i))) i)
  choose 𝓡 r exact near using fun i => (reach (a i).1).exists_leads
  have := fun i => (r i).to_subtype
  obtain ⟨U, cU, sub, oG, oX⟩ := Site.exists_large ((Site.eventually_subset (c.union c')).and
    ((eventually_countable_forall.2 fun j => eventually_on (G j)).and (eventually_countable_forall.2 fun a => eventually_on (X a))))
  obtain ⟨st, z, zoom, pos, away, u, lt, bdd⟩ := exists_zoom (fun R : Σ i, 𝓡 i => exact R.1 _ R.2.2) cU
  obtain ⟨u, eq⟩ : ∃ u : Ratios, z.1 = u := ⟨⟨_, u⟩, rfl⟩
  obtain ⟨Ω, -, _, _, -, -, b, -, -, copy, on⟩ := Eigen.exists_hidden_field c (SitedFieldEmbedding.id Φ.Star.Res).toPoint (P u).fibres
    (fun f => Class.fibres_perm fun _ _ _ => (com u).copy f) fun x y i => ⟨(com u).rk_tens x y i, (com u).rk_tens x y i⟩
  have h : Hides S b := ⟨c, fun f x => ⟨Class.fibres_perm (fun _ _ _ => (com u).copy f) x, copy x f⟩, fun x => on x (by simp)⟩
  have mem ⦃ι : Type⦄ [Finite ι] ⦃Y : K.Res.Sub ι⦄ := (v u).res_mem (Y := Y) (range u)
  have move {ι : Type} [Finite ι] {Y : K.Res.Sub ι} {g : Equiv.Perm Site} (f : ∀ s ∈ S, g s = s) :=
    (v u).res_perm (Y := Y) fun _ _ _ x => ⟨off_perm f x, (φ u).map_perm f x⟩
  obtain ⟨M, σ, e⟩ := Hides.exists_partialFieldEmb_extending_family (b := b.comp (v u).res mem) ⟨c, fun f x => ⟨Class.fibres_perm (fun _ _ _ => off_perm f) x,
    (congrArg (b ·) (move f x)).trans (copy (mem x) f)⟩, fun x => h.off (mem x)⟩
  replace e {ι : Type} [Finite ι] {Y : K.Res.Sub ι} (y : (off S N).fibres Y) : M Y ∧ σ Y = b ((v u).res Y) :=
    e y (Class.fibres_le (P := off S N) (On.closed _) (fun _ _ _ x => red.on x.2) y)
  have e' {ι : Type} [Finite ι] {Y : K.Sub ι} (y : off S F Y) : M (red Y) ∧ (P u).fibres (red (φ u Y)) ∧ σ (red Y) = b (red (φ u Y)) :=
    have y : off S N Y := ⟨le y.1, y.2⟩
    (v u).res_red y ▸ ⟨(e (Class.fibres_red y)).1, mem (Class.fibres_red y), (e (Class.fibres_red y)).2⟩
  have fin {ι : Type} [Finite ι] {Y : K.Res.Sub ι} (m : M Y) : finitary Y → ∃ S : Finset Site, On S (σ Y) := fun ⟨_, f, o⟩ => ⟨f.toFinset, by simpa using σ.on m o⟩
  have l := SubField.gen_le.2 fun i => (e' (a i).1).1
  have into : F.fibres ≤ σ.preimage (.gen fun i => σ (red (A i))) :=
    gen.trans (SubField.gen_le.2 fun i => ⟨(e' (a i).1).1, SubField.gen_self (fun i => σ (red (A i))) i⟩)
  obtain ⟨k, rich, old, const⟩ := Φ.exists_consts
  obtain ⟨k', rich, old', back⟩ := h.exists_preimage_on_of_constant rich fun ι _ Y y => by
    obtain ⟨X, rfl⟩ := red_surjective Y
    obtain ⟨U, l, t, y⟩ := On.exists_countable y.2
    obtain ⟨g, e, o⟩ := exists_freshPerm t (eventually_on_off U c X)
    exact On.fixed y e ▸ red.map_perm g X ▸ Class.fibres_red ((com u).off (union_eq_right.2 l ▸ o))
  have twists : (Maass.old Φ.consts).HasTwists := .of_scalar fun t => exchangeable_of_dist_turn_perm_lt fun g ε e =>
    have ⟨Θ, p, m⟩ := Φ.rich_constants₂.packings Unit
    ⟨Θ, m, by rwa [← turnEmb_apply p, turnEmb_of_indep p ⟨∅, ⟨∅, by simp [perm_scalarGraph]⟩, by simp⟩, perm_scalarGraph, dist_self]⟩
  obtain ⟨V, place⟩ := Eigen.exists_valuations W (h.reading (zoom.reading Φ pos)) (fun i => σ (red (A i))) (fun j => σ (G j)) (fun j => usedOver Q W (Ps j))
    X (fun a => σ (red (X' a))) (Maass.old k').toClass (fun _ => SubField.perm_mem _ _)
    (fun x => by
      obtain ⟨C, m, o, i⟩ := rich.exists_isCompl_off x.1 (st.countable.union c) x.2.1
      obtain ⟨C, y, p, o', rfl⟩ := back (T := st.sitesᶜ) m (On.mono o (compl_union ..).le)
      exact ⟨_, ⟨Nullstellensatz.Constants.le_baseConstantPart m, h.bounded p (const zoom pos y o')⟩, i⟩)
    (fun i => by
      obtain ⟨m, p, e⟩ := e' (a i).1
      refine ⟨fin m ((a i).2.imp fun _ => .imp_right red.on), Metric.mem_closure_iff.2 fun ε o => ?_⟩
      obtain ⟨_, ⟨R, r, m, rfl⟩, d⟩ := Metric.mem_closure_iff.1 (near i u (Φ.spot z).2 (mul_pos (Φ.scale_pos _) pos)) ε o
      have q := (Class.HasTwists.of_scalar fun t => (com u).off ⟨∅, by simp [perm_scalarGraph]⟩).fibres_lead (Φ.spot z).2 m.1
      exact ⟨_, ⟨old' q (old (twists.fibres_lead _ m.2)), h.bounded q (eq ▸ bdd ⟨i, R, r⟩)⟩, by rwa [e, b.dist_eq p q]⟩)
    (fun j => by
      obtain ⟨⟨p, m⟩, y, f, k⟩ := hG j
      obtain ⟨a, k, i⟩ := k u
      have o : On U ((v u).res (G j)) := (on_iff cU).2 fun g f => by rw [← move (fun s m => f s (sub (.inl m))) y, On.fixed (oG j) f]
      refine ⟨fin (e y).1 f, (e y).2 ▸ h.integral (mem y) ?_⟩
      rw [k] at o ⊢
      exact (i p m).integral (fun _ m => away (sub (.inr m))) zoom pos lt (On.mono o away) i)
    (fun a => by
      obtain ⟨bdl, o, y, k⟩ := hX a
      obtain ⟨-, p, e⟩ := e' y
      have x (_ : ℕ) := On.mono (oX a) away
      refine ⟨(into (SubField.fibres_red y.1)).2, ?_⟩
      rw [k] at p e; rw [e]
      exact ⟨⟨old' p (old (SubField.fibres_red (Φ.lim_mem_closure_consts_of_plain fun _ => Φ.plain_baseSubspace _))), h.bounded p (zoom.bounded_red_lim_baseSubspace Φ pos x fun _ => ⟨bdl, le_rfl⟩)⟩,
        On.mono (On.inter (x 0) o) (compl_union ..).ge, _, p, rfl, zoom.rel_red_lim_baseSubspace Φ pos x⟩)
  exact ⟨V.comap σ (gen.trans l) (fun j => (e (hG j).mem).1) fun _ _ _ x => (into x).2, place⟩

end RankTwoForms.Integers.HugePrime
