import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.CyclicVariable
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.AuxiliaryVariable

noncomputable section
namespace RankTwoForms.Integers.Series.Smooth
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Gauss Function ValuedField Orbits Cells HugePrime
open GaussianFoundations.Motives (Qbar)
attribute [local irreducible] Acts.op

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L} {Φ : HugePrime Q W}
  {M : Width τ} {ι κ : Type} [Finite ι] [Finite κ] (x : Scene Φ) (P : x.F.Polys) (c : x.F.I → ℤ) {A : Planes.Frame W (.N τ)} (Λ : Gauss.Letter A)
  (R : Set Site) (p : RayPrime)

structure Cycle where
  (S S' : Set Site)
  (β ϖ : Φ.Star.Map Unit Unit)
  φ : Shared Φ.Star S (x.gauss P c)
  countable : S'.Countable
  le : R ∪ S ⊆ S'
  disjoint : Disjoint R S
  gen : Generators (fun t => Φ.diag (Φ.old (Gauss.flag (.N τ) Λ.long.toActs t))) Λ.long.sites S β ϖ
  cyclic : Gauss.IsCyclic x.σ.emb.symm (ordinary Φ Λ.both).toActs β ϖ φ
  divisor : Φ.Divisor S' p β ∧ Φ.Divisor S' p ϖ
  pole : Pole Φ S' p (R ∪ S)

variable {x P c Λ R p} in
theorem Cycle.off (y : Cycle x P c Λ R p) {X : x.F.K.Sub ι} (m : x.gauss P c X) (o : On R X) : off y.S (x.gauss P c) X := ⟨m, On.mono o y.disjoint.subset_compl_right⟩

def ring : Subring (x.F.K.Map Unit Unit) where
  carrier := {V | ((x.gauss P c).toClass ⊓ On R ⊓ finitary).HasMap V ∧ ∀ y : Cycle x P c Λ R p, y.φ.onMap V ∈ y.pole.ring}
  one_mem' := by simp
  zero_mem' := by simp
  mul_mem' a b := ⟨a.1.comp b.1, fun y => (congrArg (· ∈ _) (y.φ.onMap_comp (y.off a.1.1.1 a.1.1.2) (y.off b.1.1.1 b.1.1.2))).mpr (mul_mem (a.2 y) (b.2 y))⟩
  add_mem' a b := ⟨a.1.add b.1, fun y => y.φ.onMap_add (y.off a.1.1.1 a.1.1.2) (y.off b.1.1.1 b.1.1.2) ▸ add_mem (a.2 y) (b.2 y)⟩
  neg_mem' a := ⟨a.1.neg, fun y => y.φ.onMap_neg (y.off a.1.1.1 a.1.1.2) ▸ neg_mem (a.2 y)⟩

variable {x P c Λ R p}

theorem Copies.gauss {a : Φ.Star.Map ι κ} {g} (h : Copies x a g) : (x.gauss P c).HasMap g := le_adjoin _ _ _ (h.graph ▸ x.σ.emb.range_self h.mem)

theorem Copies.cycle {a : Φ.Star.Map ι κ} {g} (h : Copies x a g) (o : (On R).HasMap a) (y : Cycle x P c Λ R p) :
    (off y.S (x.gauss P c)).HasMap g ∧ y.φ.onMap g = a :=
  have m := y.off h.gauss (h.on o)
  ⟨m, Lin.Map.graph_injective <| (y.φ.graph_onMap m).trans <| (y.cyclic.of_mem ⟨h.graph ▸ x.σ.emb.range_self h.mem, m.2⟩).trans <| by
    rw [h.graph]; exact x.σ.emb.symm_apply_apply h.mem⟩

theorem Copies.mem_ring {a g} (h : Copies x a g) (f : finitary a.graph) (o : (On R).HasMap a) (m : ∀ y : Cycle x P c Λ R p, y.pole.Mem a) :
    g ∈ ring x P c Λ R p := ⟨⟨⟨h.gauss, h.on o⟩, f.imp fun _ => .imp_right h.on⟩, fun y => (h.cycle o y).2 ▸ m y⟩

theorem Cycle.room (y : Cycle x P c Λ R p) : R ∪ Λ.long.sites ⊆ y.S' := (Set.union_subset_union_right _ y.gen.le).trans y.le

theorem Rig.mem_units {Y} {C : Planes.Frame W M} (r : Rig Φ Y C) {b : (x.F.K.Map Unit Unit)ˣ} (h : Copies x r.b b.1) (l : r.sites ⊆ R)
    (k : r.room ⊆ R ∪ Λ.long.sites) (large : 5 ≤ Real.log (p : ℕ)) : b ∈ (ring x P c Λ R p).units := by
  have s (y : Cycle x P c Λ R p) : y.pole.Splits r.b := .of_divisor (On.inl (On.mono r.on_b l)) (r.divisor y.countable (k.trans y.room) large) r.ball_le
  have m : b.1 ∈ ring x P c Λ R p := h.mem_ring ⟨_, r.finite, r.on_b⟩ (On.mono r.on_b l) (s · |>.toMem)
  refine Submonoid.mem_units_of_val_mem_inv_val_mem _ m ⟨hasMap_inv m.1, fun y => (s y).divide y.pole.ring.one_mem fun z => ?_⟩
  obtain ⟨o, e⟩ := h.cycle (On.mono r.on_b l) y
  rw [← e, ← Lin.Map.mul_apply, ← Gauss.onMap_mul _ o (hasMap_inv o)]; simp

theorem ordinary_move (B : Planes.Frame W M) (g) : (ordinary Φ (B.move g)).toActs = (ordinary Φ B).toActs.map (perm g).toHom := by
  simp only [ordinary, Planes.Frame.move, Acts.map]; congr 1
  exact funext fun _ => Lin.Map.graph_injective (by simp only [← Hom.map_graph]; exact (Φ.diag.comp Φ.baseSubspaceEmb).map_perm g _)

variable [Q.Saturated] [Q.Interpolation] [HasCopies L]

variable (Φ Λ) in
theorem exists_lift [Φ.Bounds] (r : R.Countable) (d : Disjoint R Λ.long.sites) : ∃ R' : Set Site, R'.Countable ∧ Disjoint R' Λ.long.sites ∧
    ∀ {x : Scene Φ} {P c} {p : RayPrime} {V}, 5 ≤ Real.log (p : ℕ) → V ∈ ring x P c Λ R p → V.act (ball 0) ≤ ball 0 → x.Lift P c Λ R' p V := by
  obtain ⟨T, t, o, ⟨ϖ⟩⟩ := Φ.exists_generator_jump zero_le_one 0 (r.union Λ.long.finite.countable)
  refine ⟨R ∪ T, r.union t, by sites, fun {x P c p V} large m i => ⟨m.1.1.1, m.1.2, On.inl m.1.1.2, fun {S S' _ _ φ} s l d g k a b => ?_⟩⟩
  let y : Cycle x P c Λ R p := ⟨S, S', _, _, φ, s, by grind, by sites, g, k, ⟨a, b⟩, ϖ.map 0, On.mono (ϖ.on_map 0) (by sites), ϖ.act_jump (by simp),
    ϖ.divisor (d := 1) s (by grind) (fun _ => by unfold jump; split <;> simp) (fun _ _ => by grind [jump]) (by simp [jump]) (by simp) (by simpa [ϖ.least_eq])⟩
  exact Pole.Mem.integralOn (m.2 y) ((mod_act (e := φ.toPartialRankEmbedding) (y.off m.1.1.1 m.1.1.2)).mono (.ball 0)
    (φ.isValued (s.mono (by grind)) ((x.σ.valued.hasTwists x.σ.twists).mono (le_adjoin _ x.σ.emb.range _))) i)

theorem Fits.far [M.Linear] (h : Fits (.N τ) M κ fun _ l => l) : Fits x.F.low (x.F.width M) κ fun _ l => l := h.along fun _ => id

theorem Rig.mem_ring [M.Linear] [Nonempty κ] {Λ : Gauss.Letter P.frame} {Y} {C : Planes.Frame W M} (r : Rig Φ Y C) (copy : ∃ g, Y = P.frame.move g)
    (n : r.AuxiliaryBasisMemField x) (names : ∀ a, x.σ.IsLimitRepresentation (Λ.name a)) (slides : ∀ a ∈ [id, 0], x.σ.IsLimitRepresentation fun _ => (slide κ r.both.toActs fun _ => a).graph)
    (fits : Fits (.N τ) M κ fun _ l => l) (unit : ∀ᶠ i in x.F.𝒰, ¬((x.F.q i : ℕ) : ℤ) ∣ c i) (l : r.both.sites ⊆ R) (l' : P.frame.sites ⊆ R)
    {𝒴 : Ordinary x.F.low _ _} {𝒥 : Ordinary (x.F.low.mul (x.F.width M)) _ _} (hy : x.F.IsLimit (fun _ => Y) 𝒴)
    (hj : x.F.IsLimit (hQ := (x.F.low.mul (x.F.width M)).poly) (fun _ => r.both) 𝒥) (f)
    (h : Basic κ (fun _ l => l) 𝒴.toActs 𝒥.toActs (fun κ _ => kernelAt κ 𝒴.toActs (equation x.F c)) f) : f ∈ ring x P c Λ R p := by
  obtain ⟨g, rfl⟩ := copy
  have t := equation_mem x.F unit
  have lY : (P.frame.move g).sites ⊆ r.both.sites := by simp [r.sites_both]
  have old {ι κ : Type} [Finite ι] [Finite κ] {f : L.Map ι κ} (o : (On r.both.sites).HasMap f) : (On r.both.sites).HasMap (Φ.baseUltrapowerEmb.onMap f) := by
    rw [Class.HasMap, ← Hom.map_graph]; exact Φ.baseUltrapowerEmb.on o
  have slide (a) (m : a ∈ [id, 0]) : Copies x (Φ.baseUltrapowerEmb.onMap (slide κ r.both.toActs fun _ => a)) (slide κ 𝒥.toActs fun _ => a) ∧
      (On r.both.sites).HasMap (slide κ r.both.toActs fun _ => a) := by
    obtain ⟨u, v⟩ : (Fits (.N τ) M κ fun _ => a) ∧ Fits x.F.low (x.F.width M) κ fun _ => a := by
      obtain rfl | rfl := List.mem_pair.1 m; exacts [⟨fits, fits.far⟩, ⟨fits.zero, fits.far.zero⟩]
    exact ⟨copies_baseUltrapowerEmb_onMap (slides a m) (graph_graded hj (v.pow X_mem_powerRing).graded),
      by rw [slide, graded]; exact r.both.on_op _ _ (u.pow X_mem_powerRing).graded.entries⟩
  have cut (s : ℝ) := old (f := (P.frame.move g).cut Unit s) (On.mono (Frame.on_op _ _ _ (IsOper.jet .zero _).block) lY)
  have ker (κ : Type) [Finite κ] (s) : x.gauss P c (kernelAt κ P.low.toActs (equation x.F c) s) := by
    simpa using! kernelAt_adjoin (κ := κ) P.low.toActs x.σ.emb.range (equation x.F c) 1 s
  have mem : ((x.gauss P c).toClass ⊓ On r.both.sites).HasMap f := h.hasMap (by
      have k (a m) : ((x.gauss P c).toClass ⊓ On r.both.sites).HasMap _ := ⟨(slide a m).1.gauss, (slide a m).1.on (old (slide a m).2)⟩
      simpa using ⟨k id (by simp), k 0 (by simp)⟩)
    (fun s => Class.HasMap.image ⟨(n.copies_cut hy s).gauss, (n.copies_cut hy s).on (cut s)⟩ (Class.top _))
    fun κ _ s => ⟨kernelAt_move (κ := κ) P.isLimit_low hy t s ▸ SubField.perm_mem _ g (ker κ s),
      On.mono (on_kernelAt 𝒴 t s) ((hy.sites (nonempty_of_neBot (x.F.𝒰 : Filter x.F.I)).some).ge.trans lY)⟩
  refine ⟨⟨⟨mem.1, On.mono mem.2 l⟩, _, r.both.finite, mem.2⟩, fun y => ?_⟩
  have d := y.disjoint; have le := y.le; have long := y.gen.le
  obtain ⟨u, fix, eq⟩ := Site.exists_glue₂ (y.countable.mono (s₁ := y.S) (by grind)) P.frame.finite.countable 1 g (d.mono_left l').symm
    (by simpa using (d.mono_left (lY.trans l)).symm)
  have still {f : Φ.Star.Map Unit Unit} (o : (On y.S).HasMap f) : (perm u).onMap f = f :=
    Lin.Map.graph_injective (by rw [← Hom.map_graph]; exact (On.congr o fix).trans (by simp))
  have sites : (Λ.both.move u).sites = (P.frame.move g).sites ∪ Λ.long.sites := by
    simp [Λ.sites_both, Set.image_union, Set.EqOn.image_eq eq, (Set.EqOn.mono long fix).image_eq]
  have same (κ : Type) [Finite κ] {T} (h : IsOper Adm T) : (ordinary Φ (P.frame.move g)).oper κ κ T = (ordinary Φ (P.frame.move u)).oper κ κ T := by
    simp only [ordinary, Acts.oper, Acts.map_op, Frame.op_move]
    exact congrArg _ (Lin.Map.graph_injective (by simp only [← Hom.map_graph]; exact (On.congr (P.frame.on_op _ _ h.block) eq).symm))
  have ϖ : (On y.S).HasMap y.ϖ := On.mono y.gen.on_ϖ Set.sdiff_subset
  refine y.pole.mem_basic y.countable (G := fun κ _ => dilation κ (ordinary Φ (Λ.both.move u)).toActs y.ϖ * each κ y.β) r.kron (by grind) fits
    (fun κ _ => y.pole.splits_dilation y.countable _ Λ.joint.ratio (by grind) y.divisor.1 y.divisor.2 (On.inr y.gen.on_β) (On.mono y.gen.on_ϖ (by grind))
      (by simpa [flag_one] using (y.gen.act_β 1).1) y.gen.act_ϖ) (fun κ _ n => ?_) ?_ (h.map y.φ.toPHom (fun a m => ?_) (fun s => ?_) fun κ _ s => ?_)
  · have o := On.mono ((ordinary Φ (P.frame.move g)).on_oper (κ := κ) (κ' := κ) (.cut n)) ((lY.trans l).trans d.subset_compl_right)
    rw [Acts.rem]; rw [same κ (.cut n)] at o ⊢
    exact (commute_dilation (((Kron.mk Λ.joint.kronecker).map (perm u).toHom).map _) n (commute_each ϖ o)).mul_left (commute_each y.gen.on_β o)
  · have apart : Disjoint (P.frame.move g).sites C.sites := Finset.disjoint_coe.2 r.disjoint
    have off : y.S ⊆ C.sitesᶜ := by grind [r.sites_both]
    have act {a} (h : Entries Adm a) : (On C.sitesᶜ).HasMap _ := On.mono ((ordinary Φ (Λ.both.move u)).on_act h) (sites.le.trans (by grind))
    exact ((hasMap_shear @act).comp (.sum fun k _ => (hasMap_carry @act k).comp (((On _).subring κ).pow_mem (hasMap_each (On.mono ϖ off)) k))).comp
      (hasMap_each (On.mono y.gen.on_β off))
  · exact ((slide a m).1.cycle (On.mono (old (slide a m).2) l) y).imp_right (·.trans (graded_map _).symm)
  · obtain ⟨o, e⟩ := (n.copies_cut hy s).cycle (On.mono (cut s) l) y
    refine ⟨o.image (Class.top _), (y.φ.map_image o (Class.top _)).trans ?_⟩
    rw [e, ← Acts.map_jet, PHom.map_top]; rfl
  have o := On.mono (on_kernelAt (κ := κ) P.low t s) P.sites_frame.ge
  have m := y.off (ker κ s) (On.mono o l')
  have e := y.cyclic.kernel κ 1 s
  rw [(Letter.symm_kernelAt_eq_diag_baseSubspace names 1 s).2] at e; simp only [Int.cast_one, one_mul] at e
  rw [kernelAt_move P.isLimit_low hy t, ← On.congr o eq]
  refine ⟨off_perm fix m, (y.φ.map_perm fix m).trans ((congrArg (perm u ·) e).trans ?_)⟩
  have pow (f : Φ.Star.Map κ κ) (n : ℕ) : (perm u).onMap (f ^ n) = (perm u).onMap f ^ n := map_pow ((perm u).onEnd κ) f n
  rw [← baseUltrapowerEmb_apply, kernelAt, kernelAt, Acts.rem, Acts.rem, same κ (isMonic_at (const_mem_integers 1) s).rem]
  simp [ordinary_move, dilation, pow, still ϖ, still y.gen.on_β, Acts.map_oper]
  simp [ordinary, Acts.map_oper, baseUltrapowerEmb]

end RankTwoForms.Integers.Series.Smooth
