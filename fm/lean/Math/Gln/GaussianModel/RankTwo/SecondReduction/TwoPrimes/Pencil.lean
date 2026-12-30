import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.SystemAtTwoPrimes
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ProportionsAndHulls
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.Constants

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology Finset Equiv Orbits Leaf Frames
open GaussianFoundations.Motives (Qbar)

section
variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} [PolyClosed R] [Q.Linear] {K : Lin} [Tensor K] [ValuedField K] {𝒜 : Ordinary Q R K} {x : Row ℕ 𝒜}
  {κ : Type} [Finite κ] {T : Set Site}

theorem Frames.Long.near_jets {B σ η} (h : Long x B σ) (e : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ᶠ m in atTop,
    Mostly η fun g => dist (red (x.relations (Fin n) (B g) (evenly n m))) (x.jets (Fin n) (B g) n) / n := by
  obtain ⟨b, c⟩ := h.circles
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (34 * (b + 2))).eventually_le_const e] with n p big
  obtain ⟨ε, ⟨u, v⟩, q : 0 < ε⟩ := (((c.uniform (n + n + n)).and (c.bound_error (n + n + n))).and self_mem_nhdsWithin).exists
  filter_upwards [(tendsto_evenly n.cast_nonneg).eventually (fine_thin (div_pos q three_pos))] with m ⟨t, r⟩
  generalize evenly n m = D at *
  have t' : Thin ε (D + D + D) := ((t.add t).add t).mono (add_thirds ε).le
  have n0 : 0 < mass D := by simpa [r]
  have fit := le_card_ceil (mass D)
  have main := small_of_leaves (δ := 34 * (b + 2)) ((h.continuous_fibre t.nonneg).dist (h.continuous_jets n0.le fit)) (by fun_prop) (fun _ => dist_nonneg) fun g => by
    have k := c.circle g
    have w := ((k.continuous_window t'.nonneg (mass D) (mass D)).dist (k.continuous_jets n0.le fit)).const_mul 2
    have i := k.continuous_error t'.nonneg
    have u := u _ t' (by simp [r]) n0.le fit n0 le_rfl le_rfl (by simp [n0.le]) g 0
    have v := v _ t' (by simp [r]) g 0
    simp only [zero_add] at u v
    refine (MeasureTheory.integral_mono (((k.continuous_fibre t.nonneg).dist (k.continuous_jets n0.le fit)).onCell)
      (((i.fun_add w).const_mul 2).onCell) fun θ => ?_).trans ?_
    · have a := abs_excess_fibre_sub_le (k.hasJets θ) (k.on θ) t.nonneg k.mem.1
      exact (add_le_add (le_trans (by simp [le_abs_self]) (a (x.fibre (B (g * Lattices.slide θ)) D)))
        (le_trans (by simp [le_abs_self]) (a (x.jets _ (B (g * Lattices.slide θ)) (mass D))))).trans (two_mul _).ge
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add (i.onCell) (w.onCell), MeasureTheory.integral_const_mul]
    rw [div_self n0.ne'] at u; linarith
  change Dense.Small _ fun g => dist (red (x.relations (Fin ⌈mass D⌉₊) (B g) D)) (x.jets (Fin ⌈mass D⌉₊) (B g) (mass D)) at main
  rw [r, Nat.ceil_natCast] at main
  exact ⟨_, (main.const_mul (c := (n : ℝ)⁻¹) (by positivity)).mono (by rwa [inv_mul_eq_div]), fun g => (inv_mul_eq_div ..).ge⟩

theorem excess_red_preimage_congr {β γ : K.Map κ κ} (e : β.act (ball 0) = γ.act (ball 0)) (t : T.Countable) (b : On T β.graph) (c : On T γ.graph) {Z : K.Res.Sub Unit}
    (z : On Tᶜ Z) (X) : exc (Z.pow κ) (red (β.preimage X)) = exc (Z.pow κ) (red (γ.preimage X)) := by
  obtain ⟨Y, y, rfl⟩ : ∃ Y, On Tᶜ Y ∧ ValuedField.red Y = Z := by
    obtain ⟨Y, e⟩ := red_surjective Z
    obtain ⟨S, d, s, z⟩ := On.exists_countable z
    obtain ⟨g, V, f, -, -, k, o⟩ := exists_perm_fresh s t Y
    exact ⟨perm g Y, by sites, by rw [Point.map_perm, e, On.fixed z f]⟩
  have k {β : K.Map κ κ} (b : On T β.graph) (θ) : excMod θ (Y.pow κ) (β.preimage X) = len (lat Y • β.act (ball 0)) (twist θ (β.act (ball 0)) ⊔ sub X) / θ := by
    rw [excMod, sup_comm, len_preimage β (by within), ← act_smul_eq β (ball 0), act_ball]; simp
  have a := tendsto_excMod_zero (Y.pow κ) (β.preimage X)
  simp only [k b, e] at a; simp only [← k c] at a
  simpa using tendsto_nhds_unique a (tendsto_excMod_zero ..)

theorem le_of_forall_twist {M N : K.Mod κ} {c : ℝ} (h : ∀ n : ℕ, 0 < n → twist (c / n) M ≤ N) : M ≤ N :=
  le_of_tendsto (((continuous_twist continuous_id continuous_const).tendsto' 0 M (twist_zero M)).comp (tendsto_const_div_atTop_nhds_zero_nat c))
    ((eventually_gt_atTop 0).mono h)

end

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {R : S.Realises Y} {F₀ : Far W} [F₀.Principal] {f₀ : SitedFieldEmbedding S.const.lin F₀.K} {ι : Type} [Finite ι]

variable (Y f₀) in
structure LongLeaves {Ψ} (P : F₀.PrimePolys Ψ) : Prop where
  shares {N : Piece S} {T φ} : N.Spans f₀ T φ → Disjoint P.sites T → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ m in atTop, ∀ Z, On P.sitesᶜ Z → Mostly ε fun g =>
    |exc (Z.pow _) (P.row.fibre (fun k => N.inBasis Y f₀ φ (F₀.fixed g k)) (evenly n m)) / n - F₀.gauss.share (red <| N.inBasis Y f₀ φ ·) Z|
  dense (N : Piece S) : Disjoint P.sites N.sites → IsDense P.row F₀.gauss F₀.w F₀.plane (f₀ N.C) (N.kernel Y F₀ f₀) fun g k => N.kernel Y F₀ f₀ (F₀.fixed g k)

namespace Link
variable (Λ : Link R F₀ f₀)

abbrev ground := Series.ground Λ.P.toPolys Λ.B Λ.P.c

theorem sites_eq : Λ.P₀.sites = Λ.P.low.sites := Λ.P₀.sites_eq.trans Λ.P.sites_frame

theorem res_mem {Z : F₀.K.Res.Sub ι} : Λ.field.fibres Z → Λ.ground (Λ.valued.res Z) :=
  Λ.valued.res_mem fun _ _ _ x => Gauss.le_adjoin _ _ _ (Λ.mem x)

def down : SitedFieldEmbedding Λ.field.fibres.lin Λ.leaves.field.lin :=
  Λ.valued.resField.toSitedFieldEmbedding.codRestrict _ fun _ _ Z => by rw [PartialFieldEmb.toFEmb_apply]; exact Λ.leaves.galois.le (Λ.res_mem (SubField.incl_mem _ Z))

theorem incl_down (Z : Λ.field.fibres.lin.Sub ι) : Λ.leaves.field.incl (Λ.down Z) = Λ.valued.res (Λ.field.fibres.incl Z) := by simp [down]

def prime : Uniformiser Λ.P.low := ⟨fun i => intEmb (Λ.F.p i.1).gen, Λ.F.integral_gen_pow, Λ.P.isLimit_low.image_ball_gen⟩

theorem emb_rem (n k : ℕ) {ε : ℚ} (z : 0 ≤ ε) : Λ.field (Λ.P₀.rem (Fin n) (F₀.primeWidth.root k ε)).graph ∧
    Λ.emb (Λ.P₀.rem (Fin n) (F₀.primeWidth.root k ε)).graph = (Λ.P.low.rem (Fin n) (Λ.F.low.root k ε)).graph :=
  by
  unfold Acts.rem
  rw [Λ.P₀.graph_oper (IsMonic.root (Q := F₀.primeWidth) (.nat k) (Rat.cast_nonneg.2 z)).rem,
    Λ.P.isLimit_low.oper (IsMonic.root (Q := Λ.F.low) (.nat k) (Rat.cast_nonneg.2 z)).rem]
  exact Λ.emb_compatibility (Λ.isKnown.rem n k ε z)

theorem mod_lattice {n} (m : Λ.field.mods (Λ.P₀.scaled.lattice (Fin n))) : Λ.valued.mod (Λ.P₀.scaled.lattice (Fin n)) = Λ.prime.lattice (Fin n) := by
  have p {ε : ℚ} (z : 0 ≤ ε) : Λ.field (Λ.P₀.polys (Fin n) ε) ∧ Λ.emb (Λ.P₀.polys (Fin n) ε) = Λ.P.low.polys (Fin n) ε := by
    have ⟨a, b⟩ := Λ.emb_rem n 0 z
    simp only [Acts.polys, Acts.cut_eq, Lin.Map.range, Lin.Map.image]
    delta Planes.Width.root at a b
    simp only [Nat.cast_zero, map_zero, sub_zero] at a b
    exact ⟨Class.relImage _ a (Class.top _), by rw [PHom.map_relImage _ a (Class.top _), ← b]; simp⟩
  have s (c j : ℕ) : Λ.field.mods (stair (Fin n) Λ.P₀.toOrdinary (Nat.card (Fin n) / c) j) ∧
      Λ.valued.mod (stair (Fin n) Λ.P₀.toOrdinary (Nat.card (Fin n) / c) j) = stair (Fin n) Λ.P.low (Nat.card (Fin n) / c) j := by
    induction j with
    | zero => exact ⟨Class.bot _, by simp [stair]⟩
    | succ j i =>
      have ⟨a, b⟩ := p (ε := (j + 1) * (Nat.card (Fin n) / c)) (by positivity)
      push_cast at a b
      have l : Λ.field.mods (lat _) := Class.inf _ (Class.submoduleClass_sub a) (Class.submoduleClass_ball 0)
      exact ⟨Class.sup _ i.1 (Class.submoduleClass_twist _ l), by
        rw [stair, PHom.map_sup _ i.1 (Class.submoduleClass_twist _ l), i.2, Λ.valued.mod_twist (M := lat _) _ l, Λ.valued.mod_lat a, stair, ← b]⟩
  have a {c} (z : 0 < c) := Λ.P₀.scaled.stair_mem_Icc (κ := Fin n) z
  have b {c} (z : 0 < c) := Λ.prime.stair_mem_Icc (κ := Fin n) z
  refine le_antisymm (le_of_forall_twist (c := Nat.card (Fin n)) fun c z => le_trans ?_ (b z).2) (le_of_forall_twist fun c z => (b z).1.trans ?_) <;> rw [← (s c c).2]
  · rw [← Λ.valued.mod_twist _ m]; exact (Λ.valued.mod_le_iff (Class.submoduleClass_twist _ m) (s c c).1).2 (a z).1
  · exact (Λ.valued.mod_le_iff (s c c).1 m).2 (a z).2

theorem emb_natural {A : ℕ → F₀.K.Sub Unit} {A'} (h : ∀ k, Λ.field (A k) ∧ Λ.emb (A k) = A' k) (n m : ℕ) :
    Λ.field (Λ.P₀.scaled.natural (Fin n) A (evenly n m)) ∧
      Λ.emb (Λ.P₀.scaled.natural (Fin n) A (evenly n m)) = Series.collision Λ.P.toPolys (Fin n) 1 A' (evenly n m) := by
  have z (k) : Λ.field (Λ.P₀.scaled.zeros (Fin n) (evenly n m) k) ∧
      Λ.emb (Λ.P₀.scaled.zeros (Fin n) (evenly n m) k) = Gauss.kernelAt (Fin n) Λ.P.low.toActs (fun _ => k) (evenly n m k) := by
    obtain ⟨ε, z, e⟩ : ∃ ε : ℚ, 0 ≤ ε ∧ ε = evenly n m k := ⟨if k < m then n / m else 0, by positivity, by simp [evenly, apply_ite Rat.cast]⟩
    have ⟨a, b⟩ := e ▸ Λ.emb_rem n k z
    exact ⟨Class.relPreimage _ a (Class.bot _), (PHom.map_relPreimage _ a (Class.bot _)).trans (congrArg₂ _ b (by simp))⟩
  have c (k) := Class.sup _ (z k).1 (Class.pow (κ := Fin n) _ (h k).1)
  refine ⟨Class.finsetInf _ fun k _ => c k, (PHom.map_finsetInf _ fun k _ => c k).trans (inf_congr rfl fun k _ => ?_)⟩
  simp [PHom.map_sup _ (z k).1 (Class.pow _ (h k).1), z, h]

theorem exists_basis (n) {V : Set Site} (v : V.Countable) (d : Disjoint Λ.P.low.sites V) : ∃ (β : F₀.K.Map (Fin n) (Fin n)) (T : Set Site), Λ.field β.graph ∧
    β.act (ball 0) = Λ.P₀.scaled.lattice (Fin n) ∧ T.Countable ∧ Λ.P.low.sites ⊆ T ∧ Disjoint V T ∧ On T β.graph := by
  obtain ⟨β, m, e⟩ := Λ.basis n
  obtain ⟨g, T, f, t, -, k, o⟩ := exists_perm_fresh Λ.P.low.countable v β.graph
  refine ⟨(perm g).onMap β, _, ?_, ?_, Λ.P.low.countable.union t, Set.subset_union_left, d.symm.union_right k, by rwa [← Hom.map_graph]⟩
  · rw [← Hom.map_graph]; exact Λ.field.perm_mem g m
  · simpa [e, Lies.fixed (Λ.sites_eq ▸ Λ.P₀.scaled.lies_lattice) f] using (move_act β g (ball 0)).symm

variable {Λ}

theorem Has.hasPencils {O A X} (h : Λ.Has O A X) (long : LongLeaves Y f₀ Λ.P₀) : HasPencils Λ.field.fibres.incl Λ.down F₀.gauss (red <| A ·) X := by
  refine ⟨fun z => Point.on _ (h.on z), fun ε e => ?_⟩
  obtain ⟨N, φ, ψ, h, -, rfl, x⟩ := h
  filter_upwards [long.shares h.fst (Λ.sites_eq ▸ X.disjoint) ε e, (h.snd.long R X.disjoint).near_jets e] with n a b V v d
  obtain ⟨m, a, b, m0⟩ := (a.and (b.and (eventually_gt_atTop 0))).exists
  obtain ⟨β, T, mem, act, t, le, k, o⟩ := Λ.exists_basis n (v.union X.countable) (d.union_right X.disjoint)
  rw [Set.disjoint_union_left] at k
  have nat (g) := Λ.emb_natural (h.fixed g) n m
  have z := evenly_nonneg n m
  have on₀ (g j) := h.fst.on_kernel (on_value R _ (F₀.fixed g j)); have on (g j) := h.snd.on_kernel (on_value R _ (Λ.F.fixed g j))
  have off (g j) := On.compl (on₀ g j) (Λ.sites_eq ▸ X.disjoint : Disjoint Λ.P₀.sites _)
  let C (g) := β.preimage (Λ.P₀.scaled.natural (Fin n) (fun k => N.inBasis Y f₀ φ (F₀.fixed g k)) (evenly n m))
  have c (g) : Λ.field (C g) := Class.HasMap.preimage mem (nat g).1
  choose B eq using fun g => Λ.field.fibres.exists_incl (Λ.field.fibres_red (c g))
  refine ⟨T, B, k.1, t, fun g => ?_, fun {Z} y => ?_, fun {K} _ j Z y => b.of_le fun g => ?_⟩
  · rw [← Λ.field.fibres.incl.on_iff, eq]
    exact Point.on _ (Class.HasMap.preimage (On.inl o) (Class.finsetInf _ fun j _ =>
      Class.sup _ (On.inl (On.mono (Λ.P₀.scaled.on_zeros z j) (Λ.sites_eq ▸ le))) (On.inr (Class.pow _ (on₀ g j)))))
  · refine (a Z (On.mono y (Set.compl_subset_compl.2 (Λ.sites_eq ▸ le)))).of_le fun g => le_of_eq ?_
    rw [eq, excess_red_preimage_congr act t o (On.mono Λ.P₀.scaled.on_dilate (Λ.sites_eq ▸ le)) y,
      excess_fibre_eq_relations (κ := Fin n) (off g) (On.mono y (Set.compl_subset_compl.2 (Λ.sites_eq ▸ le))) z (by simp [mass_evenly _ m0]), Λ.P₀.scaled.relations_eq (off g) z]
  have mem' (i) : Λ.B (N.inBasis Y Λ.f ψ (Λ.F.fixed g i)) := (h.fixed g i).2 ▸ Λ.mem (h.fixed g i).1
  have gr := (Λ.emb.graph_onMap mem).symm
  have ⟨p, q⟩ := CountableFieldCopy.act_ball mem gr
  rw [act] at p q
  let σ := Series.compose (j.toPartialFieldEmb ⊤) Λ.leaves.field.toLin fun _ _ _ _ => trivial
  have tr := Λ.traceless (σ.restrict Λ.leaves.galois.le) (evenly n m) (gr ▸ Λ.mem mem) (q.symm.trans (Λ.mod_lattice p)) (gr ▸ Λ.emb.on mem o) le
    (A := fun k => N.inBasis Y Λ.f ψ (Λ.F.fixed g k)) (fun i => ⟨mem' i, On.compl (on g i) k.2.symm⟩) y
  have s (U : Λ.leaves.field.lin.Sub (Fin n)) : j U = σ (Λ.leaves.field.incl U) := congrArg (j ·) (Λ.leaves.field.toLin_incl U).symm
  have rel : Series.collision Λ.P.toPolys (Fin n) (fun i => intEmb (Λ.F.p i.1).gen / Λ.P.c i.1) (fun k => N.inBasis Y Λ.f ψ (Λ.F.fixed g k)) (evenly n m) =
      Λ.P.points.relations _ (fun k => N.inBasis Y Λ.f ψ (Λ.F.fixed g k)) (evenly n m) := inf_congr rfl fun i _ => by
    rw [Gauss.cond_eq Λ.P.low (Λ.P.points.isMonic_root i (z i)) (On.compl (on g i) X.disjoint)]
    unfold Row.root Gauss.kernelAt; simp only [Λ.P.points_pt, mul_div_assoc]
  have r : Λ.leaves.field (red (Λ.P.points.relations (Fin n) (fun k => N.inBasis Y Λ.f ψ (Λ.F.fixed g k)) (evenly n m))) :=
    rel ▸ Λ.leaves.galois.le (SubField.fibres_red (Class.finsetInf _ fun i _ =>
      Class.sup _ (Gauss.kernelAt_adjoin _ _ _ i _) (Class.pow _ (Gauss.le_adjoin _ _ _ (mem' i)))))
  rw [rel, ← (nat g).2, ← Λ.emb.map_preimage mem (nat g).1, ← Λ.valued.res_red (c g), ← eq, ← Λ.incl_down] at tr
  rw [s, s, ← show exc _ (σ _) = exc _ (σ _) from tr, ← sub_div, abs_div, n.abs_cast, abs_sub_comm]
  gcongr
  exact (dist_excess_le_dist ..).trans ((σ.dist_eq r (SubField.incl_mem ..)).trans (congrArg _ (x.jet g n))).le

end RankTwoForms.Integers.Link
