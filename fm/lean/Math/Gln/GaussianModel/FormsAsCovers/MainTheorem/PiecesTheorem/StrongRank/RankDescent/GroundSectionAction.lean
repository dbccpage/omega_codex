import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.ConversionNaturalTests

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Robustness Robustness.Link.Wide Tests.Filtration
open GaussianFoundations.Laurent (OpField)
open Summit.Model (dim reach blockRank)
open Products.Rough (ex dm Finite')
open Robustness.Link (kos)
open Robustness.Covers (Cvx)
open Transport (IsAmple)
open Grand.Limit (Divisors)

variable {P A ι L : Type} [Divisors P] [Ring A] [OpField L] {d N : ℕ} {X : Summit.Model P d} {Y : X.Over} {F : Tests.Filtration (convex P) d A} {H : (convex P).Convex} {a h : Deg H}
  {K K' : ι → Type} [∀ i, OpField (K i)] [∀ i, OpField (K' i)] {𝒵 𝒱 : ι → Set (Deg H)} {η : ℝ}

def termComparisonBound (d : ℕ) : ℕ := (d + 1 + (d + 1) + 1) * (d + 1 + (d + 1) + (d + 1) + 1)

theorem kos_axes [NeZero d] {M : GrMod (Y.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} (am : IsAmple (Y.all.rich H) h) (𝔸 : Axes (Y.all.deg H) d) (deg : 𝔸.h = h)
    (l : ∀ n ≤ 2 * termComparisonBound d, kos Rk M 𝔸.cen h (a + n • h) ≤ .ofReal η) : kos Rk M am.axes.cen h a ≤ .ofReal ((2 ^ termComparisonBound d : ℕ) * η) := by
  subst deg
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Nat.cast_pow]
  refine Link.kos_product Rk (y := 𝔸.cen) (w := 𝔸.cen) (z := am.axes.cen) (g := 𝔸.h) (g' := 𝔸.h) (m := d + 1) (Ω := fun n => {b | ∃ j, j + n ≤ termComparisonBound d ∧ a + j • 𝔸.h = b}) 𝔸.mem 𝔸.mem am.axes.mem
    (fun i j => Set.mem_of_eq_of_mem (congrArg Subtype.val (mul_pow (𝔸.cen i) (𝔸.cen j) _)) (Ideal.mul_mem_left _ _ 
      (Transport.mem_span (𝔸' := am.axes) (A := Y.all.rich H) am.nef (sub_self ((d + 1) • 𝔸.h) ▸ zero_mem _) (SetLike.pow_mem_graded (d + 1) (𝔸.mem j)))))
    ⟨fun _ _ _ _ ⟨j, _, e⟩ => ⟨j, by omega, e⟩, ?_⟩ (fun _ ⟨j, _, e⟩ => and_self_iff.2 (e ▸ l j (by omega))) (n := termComparisonBound d) (by unfold termComparisonBound; ring) a ⟨0, by simp, by simp⟩
  rintro v m n _ ⟨j, _, rfl⟩
  obtain rfl : v = 𝔸.h := by simpa using m
  exact ⟨j + 1, by omega, by module⟩

instance : HasNarrow Y.all := ⟨Y.exists_central, fun H => ⟨Y.narrow H, fun _ => rfl⟩⟩

variable (Y H) in
noncomputable abbrev root : Into Y.all H X.self := ⟨Diagonal.PartialClassEmbedding.ground Y, Diagonal.PartialClassEmbedding.ground_mem Y, Diagonal.PartialClassEmbedding.isProper_ground Y H⟩

variable (Y H) in
noncomputable abbrev even : Into Y.all H X.self := ⟨(Diagonal.PartialClassEmbedding.ground Y).comp ((moveHom GaussianFoundations.TestsBoundedBy.even).compLeft ℕ), fun m => Diagonal.PartialClassEmbedding.ground_mem Y (move_mem _ m), by
  have fixed (x : Subring.center X.self.Ring) : (moveHom GaussianFoundations.TestsBoundedBy.even).compLeft ℕ x.1 = x := funext fun n => by
    obtain ⟨g, e⟩ := Grand.Variety.exists_move_on GaussianFoundations.TestsBoundedBy.even (Set.countable_singleton (x.1 n))
    obtain ⟨θ, u, -, k⟩ := OpField.swaps g ∅ (fun _ => x.1 n) Set.countable_empty nofun
    exact (e _ rfl).trans (u.mul_left_injective ((k 0).symm.trans (congrFun (Subring.mem_center_iff.1 x.2 fun _ => θ) n)))
  have := Diagonal.PartialClassEmbedding.isProper_ground Y H
  exact ⟨by simpa only [RingHom.comp_apply, fixed] using this.central, by simpa only [RingHom.comp_apply, fixed] using this.spans⟩⟩

theorem fn_move (s : Y.Ring) : Y.fn ((moveHom GaussianFoundations.TestsBoundedBy.even).compLeft ℕ s) = Grand.Variety.ev (Y.fn s) := (move_mk _ s).symm

theorem fn_even (s) : Y.fn ((even Y H).ring s) = Grand.Variety.ev (Y.fn (Diagonal.PartialClassEmbedding.ground Y s)) := by
  simp only [RingHom.comp_apply, Diagonal.PartialClassEmbedding.fn_ground]; exact (congrArg _ (fn_move (Y := X.self) s)).trans (Grand.Variety.map_ev ..)

noncomputable abbrev byTerms (W : GrMod (Y.wide.deg H) (ModuleCat.{0} Lᵐᵒᵖ)) := (even Y.flat H).map.res ((Into.flat Y H).map.res W)

theorem byTerms_act (W : GrMod (Y.wide.deg H) (ModuleCat.{0} Lᵐᵒᵖ)) {b s} (m : s ∈ X.self.all.sec ↑(b - a)) :
    (byTerms W).act a b (X.self.all.of (b - a) s) = W.act a b (Y.wide.of (b - a) (Grand.Variety.ev (Y.flat.fn (Diagonal.PartialClassEmbedding.ground Y.flat s)))) :=
  ((even Y.flat H).map.res_act _ m).trans (((Into.flat Y H).map.res_act W ((even Y.flat H).mem m)).trans (congrArg (W.act a b <| Y.wide.of (b - a) ·) (fn_even (H := H) s)))

theorem form_eq [F.IsWhole] (p : 0 ≤ a.1) : ((F.cox H).form a).g = a ∧ ((F.cox H).form a).x = F.of a 1 := ⟨Tests.Cox.form_g .., by simp only [Tests.Cox.form, show 0 ≤ (F.cox H).ord a from p]; rfl⟩

theorem Mild.onto {𝒰} {h : ι → Deg H} [F.IsWhole] {V : ∀ i, GrMod (F.deg H) (ModuleCat.{0} (K i)ᵐᵒᵖ)} (m : Mild 𝒰 h 𝒵 𝒱 V) {i} (s : Suits N (h i) (𝒵 i) (𝒱 i)) (k) :
    Generic.IsOnto (V i) (kindOf F (𝒵 i) (𝒱 i)) (h i) k := by
  rintro n l _ ⟨z, o, rfl⟩
  have c : Cvx (n • h i - z) := ((Cvx.of (s.pole z o).2).add (s.nef.smul (sub_nonneg.2 (Nat.one_le_cast.2 (Finset.mem_Icc.1 l).1)))).congr
  obtain ⟨x, y⟩ := m.unit i c z o
  rw [(form_eq (s.pole z o).1.2).1, (form_eq (s.pole z o).1.2).2]
  have _ := m.space i c; have t := m.space i (a := n • h i) (s.nef.smul n.cast_nonneg).congr
  have _ : Finite' (K i) ((V i).obj (n • h i)) := ⟨Rk_ne_top t.fg_top _⟩
  rw [← y, sub_add_cancel, reach, sub_sub_cancel] at x
  exact (ModuleCat.epi_iff_range_eq_top _).2 (top_unique (Summit.Model.saturated_range _ ((Rk.real_eq_zero_iff (Rk.ne_top _ _)).1 ((Products.Rough.ex_of_le le_top).trans (sub_eq_zero.2 x.symm)))))

theorem onto_res [F.IsWhole] [HasNarrow F] (e : Into F H Y) {V : GrMod (F.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} {𝒵 𝒱 k} (s : Suits N h 𝒵 𝒱) (o : Generic.IsOnto V (kindOf F 𝒵 𝒱) h k) :
    Generic.IsOnto (e.map.res V) (kindOf Y.all 𝒵 𝒱) h k := by
  rintro n l _ ⟨z, m, rfl⟩
  have := e.map.res_act (a := n • h - z) (b := n • h) V (Y.all.one (by simpa using (s.pole z m).1.2))
  rw [← map_sub, sub_sub_cancel, map_one] at this
  replace o := o n l _ ⟨z, m, rfl⟩
  rw [(form_eq (s.pole z m).1.2).1, (form_eq (s.pole z m).1.2).2] at o ⊢
  exact (congrArg Epi this).mpr o

structure Kept [NeZero d] (Y : X.Over) (D : Scales ι (X.self.all.rich H)) (N : ℕ) (𝒵 𝒱 : ι → Set (Deg H)) : Prop where
  kind (i : ι) : D.κ i = kindOf X.self.all (𝒵 i) (𝒱 i)
  suits (i : ι) : Suits N (D.h i) (𝒵 i) (𝒱 i)
  wide {i : ι} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {Q : (Y.wide.axes H).Mod R} :
    (kindOf _ (𝒵 i) (𝒱 i)).Has (D.h i) Q → D.t i ((even Y.flat H).cx ((Into.flat Y H).cx Q)) = D.t i ((root Y H).cx ((Into.old Y H).cx Q))

theorem Suits.mono {𝒵 𝒱 n} (s : Suits N h 𝒵 𝒱) (p : 0 < n) (l : n ≤ N) : Suits n h 𝒵 𝒱 := { s with kill := fun z m => (s.kill z m).imp_right (·.mono s.nef (by gcongr)) }

set_option maxHeartbeats 800000 in
theorem exists_reads (d : ℕ) [NeZero d] : ∃ n : ℕ, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {D : Scales ι (X.self.all.rich H)} {N 𝒵 𝒱 η x} {K K' : ι → Type} [∀ i, OpField (K i)]
    [∀ i, OpField (K' i)] [∀ i, Algebra ℚ (K i)] [∀ i, Algebra ℚ (K' i)] {V : ∀ i, GrMod (Y.all.deg H) (ModuleCat.{0} (K i)ᵐᵒᵖ)} {V' : ∀ i, GrMod (X.self.all.deg H) (ModuleCat.{0} (K i)ᵐᵒᵖ)}
    {W : ∀ i, GrMod (Y.wide.deg H) (ModuleCat.{0} (K' i)ᵐᵒᵖ)}, n ≤ N → X.IsBig H → Kept Y D N 𝒵 𝒱 → Mild D.𝒰 D.h 𝒵 𝒱 V → (∀ i, Widens (V i) (W i)) → 0 ≤ η →
    (∀ᶠ i in D.𝒰, ∀ a ∈ ray (D.h i) n, kos Rk (V i) (IsAmple.axes (A := Y.all.rich H) (D.ample i)).cen (D.h i) a ≤ .ofReal η) → D.Reads η (R := fun i => (K i)ᵐᵒᵖ) V' x →
    (∀ i {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} {s : β → α → _}, (∀ j l, s j l ∈ X.self.all.sec ↑(b j - a l)) →
      blockRank (V i) a b (fun j l => Y.all.of (b j - a l) (Diagonal.PartialClassEmbedding.ground Y (s j l))) = blockRank (V' i) a b fun j l => X.self.all.of (b j - a l) (s j l)) →
    ∃ y, D.Reads (n * η) (R := fun i => (K' i)ᵐᵒᵖ) (byTerms <| W ·) y ∧ ∀ ε > 0, ∀ᶠ i in D.𝒰, |x i - y i| ≤ Generic.Scale.slack d * (n * η) + ε := by
  obtain ⟨n, serves, pos⟩ := ((eventually_serves d (Generic.reach d)).and (eventually_gt_atTop 0)).exists
  refine ⟨n * (d + 2) + Generic.reach d, fun {P ι} _ X Y H D N 𝒵 𝒱 η x K K' _ _ _ _ V V' W le big kept m w η0 reg reads same => ?_⟩
  have low : n ≤ n * (d + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have s i := (kept.suits i).mono pos (by omega)
  have am i : IsAmple (Y.all.rich H) (D.h i) := D.ample i
  obtain ⟨Q, deep, shades⟩ := AreBoundedUniformlyThick.round_wide (Y := fun _ => Y) (H := fun _ => H) serves (m.areFirm s) w (fun _ => big) (s · |>.pos) (am · |>.axes) (fun _ => rfl)
    fun i j => (Values.scalars (am i).axes j).2
  have row {i a} (k : a ∈ D.rows i) : Cvx a ∧ Cvx (Generic.reach d • D.h i - a) := by
    obtain ⟨j, l, e⟩ := k
    have p := (s i).nef.smul (sub_nonneg.2 (Nat.one_le_cast.2 (Finset.mem_Icc.1 l).1)); have q := (s i).nef.smul (sub_nonneg.2 (Nat.cast_le.2 (Finset.mem_Icc.1 l).2))
    obtain rfl | ⟨_, ⟨z, o, rfl⟩, rfl⟩ := kept.kind i ▸ e
    exacts [⟨(p.add (s i).nef).congr, q.congr⟩, by rw [Tests.Cox.form_g]; exact ⟨(p.add (.of ((s i).pole z o).2)).congr, (q.add (.of ((s i).pole z o).1.1)).congr⟩]
  replace shades : ∀ᶠ i in D.𝒰, Generic.IsNearIsoOnRows ((n * (d + 2) + Generic.reach d : ℕ) * η) (W i) (Q i) (D.rows i) ((fun j : ℕ => j • D.h i) '' Finset.Icc 1 (Generic.reach d)) :=
    reg.mono fun i reg => (shades i η η0).mono (fun _ k => (row k).2) (Set.forall_mem_image.2 fun j l => ⟨(row (Generic.rung l).2).1, List.forall_mem_cons.2
      ⟨fun _ _ => reg _ (ray_add (j := Generic.reach d) ⟨1, ⟨le_rfl, (Finset.mem_Icc.1 l).elim le_trans⟩, one_smul ..⟩ (by omega)),
        List.forall_mem_singleton.2 fun _ _ => reg _ (ray_add ⟨j, Finset.mem_Icc.1 l, rfl⟩ (by omega))⟩⟩) (by rw [← mul_assoc]; gcongr; simp)
  have key {U : ∀ i, GrMod (X.self.all.deg H) (ModuleCat.{0} (K' i)ᵐᵒᵖ)} {E} (deep : AreDeep (H := fun _ => H) D.𝒰 D.h 𝒵 𝒱 (fun _ => X.self.all) E) (e : ∀ i a, elen ((U i).obj a) = elen ((W i).obj a))
      (k : ∀ᶠ i in D.𝒰, Generic.IsNearIsoOnRows ((n * (d + 2) + Generic.reach d : ℕ) * η) (U i) (E i) (D.rows i) ((fun j : ℕ => j • D.h i) '' Finset.Icc 1 (Generic.reach d))) :=
    D.reads (V := U) (Q := E) (η := (n * (d + 2) + Generic.reach d : ℕ) * η) (by simpa only [Ranks.IsDeep, kept.kind] using! deep) (by positivity)
    (k.mono fun i => .intro fun a k => (e i a).trans_ne ((w i).finite (row k).1))
  refine ⟨_, key (E := fun i => (even Y.flat H).cx ((Into.flat Y H).cx (Q i))) (fun ε p => (deep.into (fun _ => .flat ..) ε p).mono fun _ k => k.mono fun _ k =>
    ⟨Into.has_wideDirectImage _ k.1, (Into.gauge_wideDirectImage_le ..).trans k.2⟩) (fun _ _ => rfl) (shades.mono fun _ k => (k.direct (Into.flat Y H).proper.axes).direct (even Y.flat H).proper.axes), fun ε p => ?_⟩
  have old := key (U := fun i => (root Y H).map.res ((Into.old Y H).map.res (W i))) (E := fun i => (root Y H).cx ((Into.old Y H).cx (Q i)))
    (fun ε p => (deep.into (fun _ => .old ..) ε p).mono fun _ k => k.mono fun _ k => ⟨Into.has_wideDirectImage _ k.1, (Into.gauge_wideDirectImage_le ..).trans k.2⟩) (fun _ _ => rfl)
    (shades.mono fun _ k => (k.direct (Into.old Y H).proper.axes).direct (root Y H).proper.axes)
  refine ((reads.same (c := 1) (c' := 1) (η := (n * (d + 2) + Generic.reach d : ℕ) * η) old (by positivity) p (.of_forall fun i => ⟨by simp,
    ⟨mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 (by omega)) η0, (one_mul _).le⟩, kept.kind i ▸ onto_res _ (s i) (onto_res _ (s i) ((m.wide big s w).onto (s i) _))⟩) ?_).and
      (deep 1 one_pos).exists.choose_spec).mono fun i k => by simpa only [kept.wide k.2.1, Pi.one_apply, NNReal.coe_one, one_mul] using k.1
  obtain ⟨_, _, _, c⟩ := reads
  refine c.mono fun i c α β _ _ a b s _ => ⟨.ofReal (blockRank (V' i) (a ·) (b ·) fun j l => s l j), ENNReal.ofReal_ne_top, (one_mul _).trans ?_, (one_mul _).trans ?_⟩ <;> rw [gauge_eq]
  · have _ j : Finite' (K i) ((V' i).obj (b j)) := ⟨c.1.finite (b j).2⟩
    exact (ENNReal.ofReal_toReal (Rk.ne_top _ _)).symm
  have _ j : Finite' (K' i) (((root Y H).map.res ((Into.old Y H).map.res (W i))).obj (b j)) := ⟨(w i).finite (row (b j).2).1⟩
  obtain ⟨t, o, e⟩ := exists_block (F := X.self.all) (a · |>.1) (b · |>.1) fun j l => s l j
  refine (ENNReal.ofReal_toReal (Rk.ne_top _ _)).symm.trans (congrArg _ (.trans (e _) (.trans ?_ (e (V' i)).symm)))
  exact (blockRank_res _ _ o).trans (((w i).same _ (fun l => (row (a l).2).1) fun j => (row (b j).2).1).trans (same i o))

end FormsAsCovers.Summit.Prime.StrongRankDescent
