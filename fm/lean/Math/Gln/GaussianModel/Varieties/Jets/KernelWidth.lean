import Gln.GaussianModel.Varieties.Jets.ChainKernel
import Gln.GaussianModel.Varieties.Jets.Different
import Gln.GaussianModel.Varieties.Jets.GroundRing

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Finset Function CategoryTheory Filter

variable {k : Type} [CommRing k] {X : Variety k} {S : Blocks} [e : Embedded X S]

local notation "𝔵" => Map.ring (Variety.fst X X)
local notation "𝔶" => Map.ring (Variety.snd X X)
local notation "𝔭" => Map.ring (Variety.fst X (Variety.prod X X))
local notation "𝔮" => Map.ring (Variety.snd X (Variety.prod X X))
local notation "e₂" => Embedded.prod (e := e) (e' := e)
local notation "e₃" => Embedded.prod (e := e) (e' := Embedded.prod (e := e) (e' := e))

theorem axes₂_val (z : Size S) (j) : ∃ p q, (z.axes₂ X).val j = 𝔶 ((z.axes X).val q) * 𝔵 ((z.axes X).val p) := by
  obtain ⟨p, a⟩ := S.axis_surjective fun i => (S.prod S).axis j (.inl i)
  obtain ⟨q, b⟩ := S.axis_surjective fun i => (S.prod S).axis j (.inr i)
  refine ⟨p, q, ?_⟩
  simp only [axes_val, a, b, mon, map_prod, map_pow]
  refine (Fintype.prod_sum_type _).trans ((mul_comm ..).trans (congrArg₂ _ ?_ ?_)) <;> exact prod_congr rfl fun i _ => congrArg (· ^ _) (MvPolynomial.aeval_X ..)

theorem axes₂_deg (z : Size S) : (z.axes₂ X).deg = (e.unit z.u, e.unit z.u) := rfl

omit e in
theorem outer_injective : Injective (outer X X).deg := fun g h q => by
  rw [outer_deg, outer_deg] at q
  exact Prod.ext congr(($q).1) congr(($q).2.2)

omit e in
theorem snd_injective {Y : Variety k} : Injective (X.snd Y).deg := Prod.mk_right_injective 0

theorem snd_cone {Y : Variety k} {T} {e' : Embedded Y T} (g) (h : g ∈ e'.cone) : (X.snd Y).deg g ∈ (Embedded.prod (e := e) (e' := e')).cone :=
  e.mem_cone_prod.2 ⟨zero_mem _, h⟩

theorem outer_cone (g) (h : g ∈ (e₂).cone) : (outer X X).deg g ∈ (e₃).cone :=
  outer_deg g ▸ e.mem_cone_prod.2 ⟨(e.mem_cone_prod.1 h).1, snd_cone _ (e.mem_cone_prod.1 h).2⟩

variable (X)

abbrev Size.lift (z : Size S) (a : ℕ) : (X.prod X).Mod ⥤ (X.prod (X.prod X)).Mod :=
  thicken (X.fst X) (e.thick z.t) ⋙ Mod.twistFunctor (X := X.prod (X.prod X)) (a • e.unit z.u, a • e.unit z.u, a • e.unit z.u)

abbrev Size.jet (z : Size S) (a : ℕ) : (X.prod X).Mod ⥤ (X.prod X).Mod := z.lift X a ⋙ (outer X X).pushFunctor

structure Large (a : ℕ) : Prop where
  thick (z : Size S) : (e₂).GoodFrom ((X.prod X).O.quot (e.thick z.t)) (a • e.unit z.u, a • e.unit z.u)
  line (z : Size S) : (e₂).GoodFrom (X.prod X).O (a • e.unit z.u, a • e.unit z.u)
  lift (z : Size S) {E : (X.prod X).Mod} [Module.Finite (X.prod X).A E] : (e₂).GoodFrom E 0 → (e₃).GoodFrom ((z.lift X a).obj E) 0
  pull (z : Size S) {E : (X.prod X).Mod} [Module.Finite (X.prod X).A E] : (e₂).GoodFrom E 0 →
    (e₃).GoodFrom (((X.snd _).pull E).twist (a • e.unit z.u, a • e.unit z.u, a • e.unit z.u)) 0

theorem eventually_size (c : S.ι → ℕ) : ∀ᶠ a : ℕ in atTop, ∀ z : Size S, c + z.t ≤ a • z.u := by
  rw [← map_add_atTop_eq_nat 1]
  exact (eventually_le c).mono fun a h z => succ_nsmul z.u a ▸ add_le_add (h _ z.pos) z.le

variable [base : Base X]

theorem eventually_large : ∀ᶠ a in atTop, Large X a := by
  have := base.noetherian
  obtain ⟨c₀, thick⟩ := exists_thick X
  obtain ⟨c₁, d₁, lift⟩ := exists_good_thicken (X.fst X) fun _ h => e.mem_cone_prod.2 ⟨h, zero_mem _⟩
  obtain ⟨c₂, d₂, pull⟩ := exists_good_pull X (X.prod X)
  have big (c) : ∀ᶠ a : ℕ in atTop, ∀ z : Size S, ∀ g ∈ e.cone, 0 + g + a • e.unit z.u - e.unit c - e.unit z.t ∈ e.cone ∧ 0 + g + a • e.unit z.u - e.unit c ∈ e.cone :=
    (eventually_size c).mono fun a h z g m => by
      rw [zero_add, sub_sub, ← e.unit_plus, ← e.unit_times, add_sub_assoc, add_sub_assoc]
      exact ⟨add_mem m (e.sub_mem_cone (h z)), add_mem m (e.sub_mem_cone (le_self_add.trans (h z)))⟩
  filter_upwards [eventually_size c₀, eventually_goodFrom _ (X.prod X).O, big c₁, big (d₁ ∘ .inl), big (d₁ ∘ .inr), big c₂, big (d₂ ∘ .inl), big (d₂ ∘ .inr)]
    with a l line a₁ a₂ a₃ b₁ b₂ b₃
  have u := e.unit_mem_cone
  refine ⟨fun z => ?_, fun z => line (Sum.elim z.u z.u) (Sum.rec z.pos z.pos), fun z E _ r v => Mod.good_twist.2 ?_, fun z E _ r v => Mod.good_twist.2 ?_⟩
  · rw [← e.unit_times]
    exact Embedded.GoodFrom.mono (e := e₂) (u := Sum.elim (c₀ + z.t) (c₀ + z.t)) (v := Sum.elim (a • z.u) (a • z.u)) (thick z.t).2 (Sum.rec (l z) (l z))
  · exact lift _ _ _ (a₁ z _ (u (v ∘ .inl))).1 E (r.up (e.mem_cone_prod.2 ⟨(a₂ z _ (u (v ∘ .inr ∘ .inl))).1,
      Set.mem_of_eq_of_mem (sub_zero _) (a₃ z _ (u (v ∘ .inr ∘ .inr))).2⟩) (zero_add _))
  · exact pull _ _ (b₁ z _ (u (v ∘ .inl))).2 E (r.up (e.mem_cone_prod.2 ⟨(b₂ z _ (u (v ∘ .inr ∘ .inl))).2, (b₃ z _ (u (v ∘ .inr ∘ .inr))).2⟩) (zero_add _))

variable {X} {a : ℕ}

include base in
theorem finite_outer (N : (X.prod (X.prod X)).Mod) [Module.Finite (X.prod (X.prod X)).A N] : Module.Finite (X.prod X).A ((outer X X).push N) := by
  have := base.noetherian
  refine finite_push _ outer_injective (fun g r h => ?_) N
  rw [outer_deg] at h
  refine box_deg_induction (C := (· ∈ (outer X X).ring.range)) h (fun x _ y m => ?_) fun _ _ => add_mem
  obtain ⟨y, rfl⟩ := exists_snd e g.2 y m
  exact ⟨_, outer_mul x y⟩

theorem Large.keeps (h : Large X a) (z : Size S) : Keeps e₂ e₂ (z.jet X a) := fun _ _ _ _ _ _ i π s =>
  Embedded.Short.push (e' := e₃) (i := (z.lift X a).map i) (π := (z.lift X a).map π) ⟨h.lift z s.left, h.lift z s.middle, h.lift z s.right,
    fun m => congrArg (·.hom m) (show (z.lift X a).map i ≫ (z.lift X a).map π = 0 by rw [← Functor.map_comp, Mod.hom_ext (f := i ≫ π) (g := 0) s.zero, Functor.map_zero]),
    shortExact_map (thicken (X.fst X) (e.thick z.t)) exactOn_thicken i π s.zero s.out⟩ _ outer_cone

omit base in
theorem Frame.stab_jet {z : Size S} {b N : ℕ} {w s} (f : Frame X (e.thick z.t) ((a + b) • e.unit z.u) (N • e.unit z.u) w)
    (hs : s ∈ (X.prod X).deg ((a + b) • e.unit z.u, (a + b) • e.unit z.u)) :
    Stab e₂ (s * 𝔵 w) ((z.jet X a).obj ((X.prod X).O.twist (b • e.unit z.u, b • e.unit z.u))) := by
  let σ := ((X.fst X).comp (X.snd (X.prod X))).pair (outer X X)
  have σp (x) : σ.ring (𝔭 x) = 𝔮 (𝔵 x) := pair_fst ..
  have σq (r) : σ.ring (𝔮 r) = (outer X X).ring r := pair_snd ..
  have σd (g : X.G × X.G × X.G) : σ.deg g = (g.2.1, g.1, g.2.2) := (congrArg (_ + ·) (outer_deg g.2)).trans (Prod.ext (zero_add _) (Prod.fst_add_snd (g.1, g.2.2)))
  clear_value σ
  have σo (r) : σ.ring ((outer X X).ring r) = 𝔮 r :=
    box_induction (fun x y => by rw [outer_mul, map_mul, σp, σq, pair_snd, map_mul]; rfl) (fun _ _ a b => by simp only [map_add, a, b]) r
  have σσ (r) : σ.ring (σ.ring r) = r := box_induction (fun x y => by simp only [map_mul, σp, σq, σo, pair_fst]) (fun _ _ a b => by simp only [map_add, a, b]) r
  let I := (e.thick z.t).map (cross (X.fst X)).ring
  have σI : I ≤ I.comap σ.ring := by
    simp only [← Ideal.map_le_iff_le_comap, I, Embedded.thick, Ideal.map_iSup, Ideal.map_pow]
    refine iSup_mono fun i => Ideal.pow_right_mono (Ideal.map_le_of_le_comap (Ideal.map_le_of_le_comap (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_)))) _
    refine Ideal.mem_comap.2 (Ideal.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (Ideal.mem_map_of_mem _ (minor_mem_diag e i j.2 j.1))))
    simp only [Embedded.minor, map_sub, map_mul, pair_fst, cross_snd, σp, σq, mul_comm]
  let L := (X.prod X).O.twist (b • e.unit z.u, b • e.unit z.u)
  let ι := toThickening₂ L (X.fst X) (e.thick z.t)
  let o : (X.snd (X.prod X)).pull L →ₗ[(X.prod (X.prod X)).A] (X.prod (X.prod X)).A := (X.snd _).descLin (𝔮).toSemilinearMap
  have ex (r) : ∃ φ : (thicken (X.fst X) (e.thick z.t)).obj L →+ (X.prod X).A, ∀ c, φ (c • ι 1) = (f.D r).along (X.fst X) (σ.ring c) :=
    ⟨QuotientAddGroup.lift _ (((f.D r).along (X.fst X)).comp (σ.ring.toAddMonoidHom.comp o.toAddMonoidHom))
      fun _ m => (f.kills r).along _ (σI (I.mul_top.le (Submodule.smul_top_le_comap_smul_top I o m))),
      fun c => congrArg (fun c => (f.D r).along (X.fst X) (σ.ring c)) <| show o (c • (X.snd _).toPull L 1) = c by
        rw [o.map_smul, Map.descLin_toPull]; exact (congrArg (c * ·) (𝔮).map_one).trans (mul_one c)⟩
  choose φ hφ using ex
  have ιm (m : L) : ι m = 𝔮 m • ι 1 := (congrArg ι (mul_one (M := (X.prod X).A) m).symm).trans (ι.map_smulₛₗ m 1)
  have onto : ∀ ξ, ∃ c : (X.prod (X.prod X)).A, c • ι 1 = ξ := (Submodule.mkQ_surjective _).forall.2 <| Map.Pull.induction _ (fun m => ⟨_, (ιm m).symm⟩)
    (fun _ _ ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, (add_smul ..).trans congr($a + $b)⟩) fun d _ ⟨c, a⟩ => ⟨d * c, (mul_smul ..).trans congr(d • $a)⟩
  refine stab_push (e := e₂) _ outer_injective ((z.lift X a).obj L) φ (fun r => ((outer X X).ring s * σ.ring ((cross (X.fst X)).ring (f.v r))) • ι 1) (fun r y ξ => ?_)
    (h := fun _ => ((b + N) • e.unit z.u, 0)) (fun _ => e.mem_cone_prod.2 ⟨e.smul_mem_cone .., zero_mem _⟩) (fun r => ?_) fun g _ ξ m => ?_
  · obtain ⟨c, rfl⟩ := onto ξ
    exact (congrArg (φ r) (smul_smul ..)).trans (by rw [hφ, map_mul, σo, FirstVariableOperator.along_mul, ← hφ]; rfl)
  · refine ((thicken (X.fst X) (e.thick z.t)).obj L).smul_mem' (Variety.mul_mem _ ((outer X X).map_mem hs) (σ.map_mem ((cross _).map_mem (f.v_mem r))) rfl)
      (Mod.mk_mem _ ((X.snd _).toPull_mem (M := L) (Mod.mem_of_eq (X.prod X).O (X.prod X).one_mem (neg_add_cancel _).symm))) ?_
    rw [outer_deg, outer_deg, cross_deg, σd]
    exact Prod.ext (show (a + b) • e.unit z.u + N • e.unit z.u + 0 = (b + N) • e.unit z.u + a • e.unit z.u by module) <|
      Prod.ext (show 0 + (a + b) • e.unit z.u + -(b • e.unit z.u) = 0 + a • e.unit z.u by module)
        (show (a + b) • e.unit z.u + 0 + -(b • e.unit z.u) = 0 + a • e.unit z.u by module)
  · obtain ⟨c, d, deg, rfl⟩ : ∃ c d, σ.ring c ∈ (X.prod (X.prod X)).deg ((a + b) • e.unit z.u, d) ∧ c • ι 1 = ξ := by
      rw [outer_deg] at m
      obtain ⟨ξ, m, rfl⟩ := m
      have := σ.map_mem (((X.snd (X.prod X)).pullLine _).hom.map_mem m)
      rw [σd] at this
      exact ⟨o ξ, _, (X.prod (X.prod X)).O.mem_of_eq this (Prod.ext (show 0 + a • e.unit z.u + b • e.unit z.u = (a + b) • e.unit z.u by module) rfl),
        LinearMap.congr_fun (Map.Pull.ext _ (u := o.smulRight (ι 1)) (v := Submodule.mkQ _) fun m => (congrArg (· • ι 1) (show o ((X.snd _).toPull L m) = 𝔮 m from Map.descLin_toPull ..)).trans (ιm m).symm) ξ⟩
    have : 𝔮 (𝔵 w) * σ.ring c - ∑ r, 𝔮 ((f.D r).along (X.fst X) (σ.ring c)) * (cross (X.fst X)).ring (f.v r) ∈ I := along_sum _ f.sum deg
    replace := I.mul_mem_left ((outer X X).ring s) (σI this)
    refine (sum_congr rfl (g := fun r => ((outer X X).ring ((f.D r).along (X.fst X) (σ.ring c)) * ((outer X X).ring s * σ.ring ((cross (X.fst X)).ring (f.v r)))) • ι 1)
      fun r _ => by rw [← hφ]; exact smul_smul _ _ (ι 1)).trans (.trans ?_ (mul_smul _ c (ι 1)))
    rw [← sum_smul, eq_comm, ← sub_eq_zero, ← sub_smul]
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ?_ trivial)
    simpa only [map_sub, map_sum, map_mul, σq, σσ, mul_sub, mul_sum, mul_assoc, mul_left_comm ((outer X X).ring s)] using this

variable (X)

theorem eventually_weak : ∀ᶠ a in atTop, ∀ c, ∃ c', ∀ (z : Size S) E, Weak e₂ (z.axes₂ X) c E → Weak e₂ (z.axes₂ X) c' ((z.jet X a).obj E) := by
  have := base.noetherian
  obtain ⟨c₀, C, frame⟩ := exists_frame X
  obtain ⟨n, d, kills⟩ := exists_kills (X.prod X)
  filter_upwards [eventually_large X, eventually_size c₀] with a large le c
  obtain ⟨c, l, framed, line⟩ := ((eventually_ge_atTop c).and ((exists_framed e₂).and (eventually_goodFrom _ (X.prod X).O))).exists
  refine ⟨(2 * C + 1) * (a + 3 ^ n * c) * n + d, fun z E w => ?_⟩
  have := w.finite
  have pos : ∀ i, 0 < Sum.elim z.u z.u i := Sum.rec z.pos z.pos
  refine ⟨finite_outer (((thicken (X.fst X) (e.thick z.t)).obj E).twist _), (large.lift z w.good).push _ outer_cone, fun j => (large.keeps z).stab w.good ?_⟩
  rw [pow_add, pow_mul]
  refine (framed _ pos E (w.mono l)).stab (large.keeps z) ((e₂).unit_mem_cone _) (line _ pos) (short_above w.good).left (kills _ pos j) fun b _ l => ?_
  obtain ⟨p, q, x⟩ := axes₂_val (X := X) z j
  obtain ⟨f⟩ := frame z.t ((a + b) • z.u) ((C * (a + b)) • z.u) (add_smul a b z.u ▸ (le z).trans le_self_add) (mul_smul ..).ge (S.axis p)
  rw [e.unit_times, e.unit_times, mon_smul, ← axes_val, ← pow_mul] at f
  refine Ideal.mem_of_dvd _ ?_ (f.stab_jet ((X.prod X).pow_mem ((z.axes₂ X).mem j) (a + b)))
  rw [map_pow]
  refine (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (Dvd.intro_left _ x.symm) _)).trans ?_
  rw [← pow_add]
  exact pow_dvd_pow _ (by nlinarith)

variable {X} in
omit base in
theorem Frame.framed {Y : Variety k} {σ : Type} (p : Map Y X) [p.Linear] {I : Ideal (X.prod X).A} [(X.prod X).Homog I] {y : Y.System σ} {c : ℕ} {g h}
    (frame : ∀ j, ∃ (w : X.A) (_ : Frame X I g h w), ∃ s ∈ Y.deg (c • y.deg - p.deg h), y.val j ^ (2 * c) = s * s * p.ring w) (E : Y.Mod) (d) :
    Framed y c (E.twist d) ((X.snd Y).push (((thicken p I).obj E).twist (g, d))) := fun j => by
  obtain ⟨w, f, s, hs, q⟩ := frame j
  let N := ((thicken p I).obj E).twist (g, d)
  let v (r) := (X.snd Y).pushLift N ((E.twist d).twist (-(c • y.deg))) ((LinearMap.lsmul _ _ ((cross p).ring (f.v r))).comp ((toThickening₂ E p I).comp (.lsmul Y.A E s)))
    fun l m hm => ((thicken p I).obj E).smul_mem' ((cross p).map_mem (f.v_mem r)) (Mod.mk_mem _ ((X.snd Y).toPull_mem (E.smul_mem hs hm))) <| by
      rw [cross_deg]; exact Prod.ext (add_comm g 0) (show p.deg h + (c • y.deg - p.deg h + (l + -(c • y.deg) + d)) = l + d by abel)
  refine ⟨f.ι, fun r => s • ⟨⟨fun m => f.eval E p r ((X.snd Y).fromPush N m), by simp only [map_add, implies_true]⟩,
    fun b m => (congrArg _ (LinearMap.map_smulₛₗ ..)).trans (f.eval_smul ..)⟩, fun r => (v r).hom,
    fun r l m hm => E.smul_mem' hs (f.eval_mem (E := E) (p := p) ((X.snd Y).fromPush_mem (N := N) hm) r) (show c • y.deg - p.deg h + (p.deg h + (l + d)) = _ by abel),
    fun r l m hm => (v r).map_mem ((E.twist d).mem_of_eq hm (add_neg_cancel_right ..).symm),
    Mod.induction _ (fun l m hm => (X.snd Y).fromPush_injective N snd_injective ?_) fun _ _ a b => by simp only [map_add, sum_add_distrib, a, b, smul_add]⟩
  rw [LinearMap.map_smulₛₗ, q, map_mul, mul_smul, map_sum]
  refine .trans ?_ (congrArg _ (f.expand (l := l + d) (Mod.mem_of_eq ((thicken p I).obj E) ((X.snd Y).fromPush_mem hm) (Prod.ext (zero_add g) rfl))))
  rw [smul_sum]
  refine sum_congr rfl fun r _ => ((X.snd Y).fromPush_pushLift ..).trans (.trans ?_ (smul_comm ..))
  rw [← (toThickening₂ E p I).map_smulₛₗ, mul_smul]; rfl

variable {X} in
def rowIso (N : (X.prod (X.prod X)).Mod) (r a : X.G) {s} (q : r + a = s) :
    row ((outer X X).push (N.twist (a, a, a))) r ≅ (X.snd X).push ((X.snd (X.prod X)).push (N.twist (s, a, a))) :=
  pushIso _ ((X.snd X).comp (X.snd _)) (((outer X X).push (N.twist (a, a, a))).twist (r, 0)) (N.twist (s, a, a)) ((outer X X).fromPush (N.twist (a, a, a))).toAddMonoidHom
    (fun x ξ => (((outer X X).fromPush _).map_smulₛₗ (𝔶 x) ξ).trans (congrArg (· • _) (pair_snd ..))) (fun g => by
      convert! (outer X X).bijOn_fromPush (N.twist (a, a, a)) ((X.snd X).deg g + (r, 0)) using 1
      rw [outer_deg, ← q]
      exact congrArg (fun d => SetLike.coe (N.deg d)) (Prod.ext (add_assoc 0 r a).symm (Prod.ext rfl (congrArg (· + a) (add_zero g).symm)))) ≪≫
  (pushIso (X.snd X) ((X.snd X).comp (X.snd _)) _ (N.twist (s, a, a)) ((X.snd (X.prod X)).fromPush (N.twist (s, a, a))).toAddMonoidHom
    (fun x => ((X.snd (X.prod X)).fromPush _).map_smulₛₗ (𝔶 x)) fun _ => (X.snd (X.prod X)).bijOn_fromPush _ _).symm

set_option maxHeartbeats 600000 in
theorem eventually_rows : ∀ᶠ a : ℕ in atTop, ∀ m : ℕ, ∃ B, ∀ c, ∃ c', ∀ (z : Size S) (E : (X.prod X).Mod) [Module.Finite (X.prod X).A E], (e₂).GoodFrom E 0 → ∀ j,
    (∀ b ≤ B, Stab e ((z.axes X).val j ^ c) ((X.snd X).push (E.twist ((b : ℕ) • e.unit z.u, b • e.unit z.u)))) →
    Stab e ((z.axes X).val j ^ c') (row ((z.jet X a).obj E) (m • e.unit z.u)) := by
  have := base.noetherian
  obtain ⟨c₀, C, frame⟩ := exists_frame X
  obtain ⟨n, d, kills⟩ := exists_kills X
  filter_upwards [eventually_large X, eventually_size c₀] with a large le m
  refine ⟨3 ^ n * (C * (m + a)) + a, fun c => ⟨c * n + d, fun z E _ good j rows => ?_⟩⟩
  let u := e.unit z.u
  let N := ((thicken (X.fst X) (e.thick z.t)).obj E).twist ((m + a) • u, a • u, a • u)
  have pos : (z.axes₂ X).deg ∈ (e₂).cone := (e₂).unit_mem_cone _
  have := finite_push (X.snd _) snd_injective (exists_snd e) N
  have framed : Framed (z.axes₂ X) (C * (m + a)) (E.twist (a • u, a • u)) ((X.snd _).push N) := Frame.framed (h := (C * (m + a)) • u) _ (fun j => by
    obtain ⟨p, q, x⟩ := axes₂_val (X := X) z j
    obtain ⟨f⟩ := frame z.t ((m + a) • z.u) ((C * (m + a)) • z.u) (add_smul m a z.u ▸ (le z).trans le_add_self) (mul_smul ..).ge (S.axis p)
    rw [e.unit_times, e.unit_times, mon_smul, ← axes_val] at f
    exact ⟨_, f, _, Mod.mem_of_eq (X.prod X).O ((X.snd X).map_mem (X.pow_mem ((z.axes X).mem q) (C * (m + a)))) (Prod.ext (sub_self _).symm (sub_zero _).symm),
      by simp only [x, map_pow]; ring⟩) E _
  have stab := framed.stab (Φ := (X.snd X).pushFunctor) (e := e₂) (e' := e) (fun _ _ _ _ _ _ _ _ s => s.push _ snd_cone) pos
    (Embedded.goodFrom_twist.2 (good.up (add_mem (nsmul_mem pos _) (nsmul_mem pos a)) (zero_add _)))
    (Embedded.GoodFrom.push (e' := e₃) (Embedded.goodFrom_twist.2 ((Embedded.goodFrom_twist.1 (large.lift z good)).up (d := (m • u, 0))
      (e.mem_cone_prod.2 ⟨e.smul_mem_cone .., zero_mem _⟩) (by exact Prod.ext (show 0 + a • u + m • u = 0 + (m + a) • u by module) (add_zero _)))) _ snd_cone)
    (kills z.u z.pos j) fun b _ l => (rows (a + b) (by omega)).of_iso ((X.snd X).pushCongr (E.twistTwist _ _ _ (add_smul a b (z.axes₂ X).deg).symm))
  rw [pow_add, pow_mul]
  exact stab.of_iso (rowIso _ _ _ (add_smul m a u).symm)

end GaussianVarieties.Jets
