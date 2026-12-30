import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Periodicity
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Pullback
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactnessForms

namespace RamanujanBound.Average

open CategoryTheory Variety Function Shift

variable {k : Type} [Field k] {P X Y : Variety k}

namespace Stage

section
variable {M L : Type} [AddCommGroup M] [Module Y.A M] [AddCommGroup L] [Module Y.A L] {J : Ideal Y.A} {x : Y.A}

variable (M J) in
def through : Ideal Y.A := (J • ⊤ : Submodule Y.A (M →ₗ[Y.A] M)).comap (.toSpanSingleton _ _ .id)

theorem mem_through : x ∈ through M J ↔ x • .id ∈ (J • ⊤ : Submodule Y.A (M →ₗ[Y.A] M)) := .rfl

theorem through_le (Φ : (M →ₗ[Y.A] M) →ₗ[Y.A] L →ₗ[Y.A] L) (e : Φ .id = .id) : through M J ≤ through L J := fun x h => by
  simpa [mem_through, e] using Submodule.smul_top_le_comap_smul_top J Φ h

theorem through_cancel {a : Y.A} (b : Bijective fun m : M => a • m) (h : a * x ∈ through M J) : x ∈ through M J := by
  let e : M ≃ₗ[Y.A] M := .ofBijective (LinearMap.lsmul _ M a) b
  have : e.symm.toLinearMap ∘ₗ ((a * x) • .id) = x • .id := LinearMap.ext fun m => e.symm_apply_eq.2 (mul_smul a x m)
  exact mem_through.2 (this ▸ Submodule.smul_top_le_comap_smul_top J (LinearMap.llcomp _ M M M e.symm.toLinearMap) h)

theorem acyclic_of_through (h : 1 ∈ through M Y.irr) : Acyclic Y M := by
  have key {L : Type} [AddCommGroup L] [Module Y.A L] (Φ : (M →ₗ[Y.A] M) →ₗ[Y.A] L →ₗ[Y.A] L) (e : Φ .id = .id) (S : Submodule Y.A L)
      (st : ∀ u, ∀ c ∈ S, Φ u c ∈ S) {c} (t : S.mkQ c ∈ Y.torsion _) : c ∈ S := by
    have step {c} (m : ∀ a ∈ Y.irr, a • c ∈ S) : c ∈ S := by
      simpa [e] using Submodule.smul_le (P := S.comap (Φ.flip c)) |>.2 (fun a ha u _ => by simpa using st u _ (m a ha)) h
    obtain ⟨n, z⟩ := mem_torsion_iff_pow.1 t
    simp only [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at z
    induction n with
    | zero => simpa using z 1
    | succ n ih => exact ih fun a ha => step fun b hb => by rw [smul_comm, smul_smul]; exact z _ (Ideal.mul_mem_mul ha hb)
  refine ⟨⟨(injective_iff_map_eq_zero _).2 fun m z => key .id rfl ⊥ (by simp) (map_mem_torsion _ (toH_eq_zero.1 z)), fun c => ?_⟩,
    fun {i} c => key (Y.mapHₗ M M (i + 1)) mapH_id ⊥ (by simp) (map_mem_torsion _ (Y.null_H M i c))⟩
  exact key (Y.mapHₗ M M 0) mapH_id (Y.toH M).range (by simp) (Y.null_coker_toH M _)

theorem tight_of_through (f : Map Y X) (h : X.irr.map f.ring ≤ (through M Y.irr).radical) : f.Tight M := by
  refine ⟨fun L _ _ => through M Y.irr ≤ through L Y.irr, le_rfl, fun L _ _ l => ⟨.pi fun j => ?_,
    l.trans (through_le (nextMap (σ := .id _) fun _ => rfl) (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)))⟩⟩
  · obtain ⟨n, m⟩ := h (Ideal.mem_map_of_mem _ (gen_mem j))
    refine acyclic_of_through (through_cancel (away_bijective L _ n) ?_)
    rw [mul_one]
    exact through_le (awayMap (σ := .id _) rfl) (away_ext (σ := .id _) rfl (awayMap_toAway _ _)) (l m)
  · exact (nextMap_toNext ..).trans (congrArg _ (hullMap_id x))

theorem equiv_mem (e : M ≃ₗ[Y.A] M) {m} : e m ∈ (J • ⊤ : Submodule Y.A M) ↔ m ∈ (J • ⊤ : Submodule Y.A M) :=
  ⟨fun h => by simpa using Submodule.smul_top_le_comap_smul_top J e.symm.toLinearMap h, (Submodule.smul_top_le_comap_smul_top J e.toLinearMap ·)⟩

end

variable {f : Map Y X} {N : X.Mod} {M : Y.Mod} (u : N →ₛₗ[f.ring] M) {J : Ideal X.A} {n : N}

theorem apply_mem (h : n ∈ (J • ⊤ : Submodule X.A N)) : u n ∈ (J.map f.ring • ⊤ : Submodule Y.A M) :=
  Submodule.smul_le (P := .comap u (J.map f.ring • ⊤)) |>.2 (fun a m n _ => by
    rw [Submodule.mem_comap, u.map_smulₛₗ]; exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ m) trivial) h

theorem mem_of_apply [X.Homog J] (hu : ∀ g, Set.BijOn u (N.deg g) (M.deg (f.deg g))) {g} (hn : n ∈ N.deg g)
    (h : u n ∈ (J.map f.ring • ⊤ : Submodule Y.A M)) : n ∈ (J • ⊤ : Submodule X.A N) := by
  let V := (((J • ⊤ : Submodule X.A N).toAddSubmonoid ⊓ (N.deg g).toAddSubmonoid).map u).comap (M.proj (f.deg g))
  let K : Ideal Y.A := ⟨⟨⟨{a | ∀ m : M, a • m ∈ V}, fun a b m => by rw [add_smul]; exact add_mem (a m) (b m)⟩, by simp⟩,
    fun c a h m => by simpa only [smul_smul, smul_eq_mul, mul_comm] using h (c • m)⟩
  have l : J.map f.ring ≤ K := Ideal.map_le_iff_le_comap.2 <| le_of_forms fun s hs m => by
    obtain ⟨n, hn, e⟩ := (hu (g - s.deg)).surjOn (M.proj_mem _ m)
    exact ⟨s.val • n, ⟨Submodule.smul_mem_smul hs trivial, N.smul_mem' s.mem hn (by abel)⟩, by rw [M.proj_smul (f.map_mem s.mem), u.map_smulₛₗ, e, map_sub]⟩
  obtain ⟨p, hp, e⟩ : u n ∈ V := Submodule.smul_induction_on h (fun a ha m _ => l ha m) fun _ _ => add_mem
  exact (hu g).injOn hp.2 hn (e.trans (M.proj_of_mem ((hu g).mapsTo hn))) ▸ hp.1

end Stage

namespace Roots

open Stage

variable {B : P.Params} {R : Roots B} {n : ℕ} {I : Ideal P.A} {G : Graph (horizontal B I) n} [P.Integral]
  [P.Homog I] {M M' : (R.stage n).Mod} {N N' : P.Mod} (h : R.Lies G M) (h' : R.Lies G M')
  {u : N →ₛₗ[(R.toBase n).ring] M} (hu : ∀ g, Set.BijOn u (N.deg g) (M.deg ((R.toBase n).deg g)))
  {u' : N' →ₛₗ[(R.toBase n).ring] M'} (hu' : ∀ g, Set.BijOn u' (N'.deg g) (M'.deg ((R.toBase n).deg g)))

include h

theorem Lies.tight {r : ℕ} (e : ∀ x ∈ I ^ r, ∀ m : M, (R.toBase n).ring x • m = 0) : (R.toBase n).Tight M := by
  have l := R.irr_le (I := I) (J := through M ((space k (Fin n)).irr.map (R.Q.snd _).ring))
    (fun x m => ⟨r, mem_through.2 (by convert Submodule.zero_mem _; exact LinearMap.ext (e _ (Ideal.pow_mem_pow m r)))⟩)
    (fun z hz => by
      obtain ⟨j, hj⟩ := G.top_notMem ⟨z, hz⟩
      obtain ⟨v, -, e⟩ := R.exists_space G
      refine ⟨_, hj, mem_through.2 ?_⟩
      convert Submodule.smul_mem_smul (Ideal.mul_mem_left _ ((R.toBase n).ring (G.bot ⟨z, hz⟩).val) (coord_mem_irr j))
        (Submodule.mem_top (x := (v M _ _ ⟨h⟩).toLinearMap)) using 1
      exact LinearMap.ext fun m => (e M _ _ ⟨h⟩ (⟨z, hz⟩, j) m).symm)
    fun q hq _ => through_cancel (h.bijective_lines q hq)
  refine tight_of_through _ (Ideal.map_le_iff_le_comap.2 fun a m => ?_)
  obtain ⟨i, hi⟩ := R.affine.out (Ideal.mem_map_of_mem _ m)
  obtain ⟨j, hj⟩ := l (Ideal.mem_map_of_mem _ m)
  have := Submodule.smul_mem_smul (Ideal.mem_map_of_mem (R.Q.fst (space k (Fin n))).ring hi) (mem_through.1 hj)
  rw [← Submodule.mul_smul, smul_smul, map_pow] at this
  exact ⟨i + j, by rw [pow_add]; exact this⟩

include hu

theorem Lies.bijOn (b g) : Set.BijOn ((h.period b).symm.toLinearMap.comp u) (N.deg g)
    (M.deg ((R.toBase n).deg g + (b - (R.toBase n).deg (R.δ G b)))) :=
  ((h.period b).toEquiv.bijOn_symm.2 ((h.period b).toEquiv.bijOn fun _ => h.period_mem (by abel))).comp (hu g)

theorem Lies.bijOn_H {r : ℕ} (e : ∀ x ∈ I ^ r, ∀ m : M, (R.toBase n).ring x • m = 0) (i b) :
    Set.BijOn ((R.toBase n).mapH i ((h.period b).symm.toLinearMap.comp u)) ((N.H i).deg (R.δ G b)) ((M.H i).deg b) := by
  simpa only [Mod.cohomologyDegreePart_twist, add_sub_cancel] using Map.Tight.bijOn (N := M.twist _) (h.tight e) _ (h.bijOn hu b) i (R.δ G b)

theorem Lies.H_eq_bot_iff {r : ℕ} (e : ∀ x ∈ I ^ r, ∀ m : M, (R.toBase n).ring x • m = 0) {i b} :
    (M.H i).deg b = ⊥ ↔ (N.H i).deg (R.δ G b) = ⊥ := by
  have b := h.bijOn_H hu e i b
  simp only [Submodule.eq_bot_iff]
  refine ⟨fun z c m => b.injOn m (Submodule.zero_mem _) (by rw [z _ (b.mapsTo m), map_zero]), fun z c m => ?_⟩
  obtain ⟨c, hc, rfl⟩ := b.surjOn m
  rw [z c hc, map_zero]

theorem Lies.good_iff {r : ℕ} (e : ∀ x ∈ I ^ r, ∀ m : M, (R.toBase n).ring x • m = 0) {b} : M.Good b ↔ N.Good (R.δ G b) := by
  have v := h.bijOn hu b (R.δ G b)
  have w := h.bijOn_H hu e 0 b
  rw [add_sub_cancel] at v
  generalize (h.period b).symm.toLinearMap.comp u = f at v w
  have c : (R.stage n).toH M ∘ f = (R.toBase n).mapH 0 f ∘ P.toH N := funext fun m => (Map.mapH_toH ..).symm
  have : Set.BijOn ((R.stage n).toH M) (M.deg b) ((M.H 0).deg b) ↔ Set.BijOn (P.toH N) (N.deg (R.δ G b)) ((N.H 0).deg (R.δ G b)) := by
    rw [← v.image_eq, ← Set.bijOn_comp_iff v.injOn, c]
    exact ⟨fun b => ⟨fun _ => N.toH.map_mem, b.injOn.of_comp, fun c m => (b.surjOn (w.mapsTo m)).imp fun _ e =>
      ⟨e.1, w.injOn (N.toH.map_mem e.1) m e.2⟩⟩, w.comp⟩
  exact ⟨fun g => ⟨this.1 g.1, fun i => (h.H_eq_bot_iff hu e).1 (g.2 i)⟩, fun g => ⟨this.2 g.1, fun i => (h.H_eq_bot_iff hu e).2 (g.2 i)⟩⟩

include h' hu' in
theorem Lies.isoOn_modIdeal {J : Ideal P.A} [P.Homog J] (l : I ≤ J.radical) (f : M ⟶ M') (g : N ⟶ N') (e : ∀ m, u' (g m) = f (u m))
    (i : P.IsoOn (horizontal B I) (Mod.modIdealMap g J).hom) :
    (R.stage n).IsoOn .univ (Mod.modIdealMap f (J.map (R.toBase n).ring)).hom := by
  have key {M : (R.stage n).Mod} (S : Submodule (R.stage n).A M) (le : J.map (R.toBase n).ring • ⊤ ≤ S) {m : M}
      (near : ∀ z ∈ horizontal B I, ∃ c : P.Form, c.val ∉ z.ideal ∧ (R.toBase n).ring c.val • m ∈ S)
      (cancel : ∀ q : (spaces k (Prod.fst : Fin R.s × Fin 2 → _)).Form, q.val ≠ 0 → ∀ m,
        MvPolynomial.aeval (fun p : Fin R.s × Fin 2 => (R.lines n p.1).val p.2) q.val • m ∈ S → m ∈ S) (y : (R.stage n).Point) :
      ∃ a ∉ y.ideal, a • m ∈ S := by
    have := R.irr_le (J := S.comap (.toSpanSingleton _ _ m))
      (l.trans (Ideal.radical_mono fun a h => le (Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ h) trivial))) near
      fun q hq x h => cancel q hq _ (by rwa [← map_smul])
    by_contra! z
    exact (R.toBase n).irr_not_le y (Ideal.map_le_iff_le_comap.1 (this.trans (y.isPrime.radical_le_iff.2 fun a h => of_not_not (z a · h))))
  refine fun y hy => ⟨Mod.injOn_of_deg _ ?_ y hy, Mod.surjOn_of_deg _ ?_ y hy⟩ <;> rintro y - d _ ⟨m, hm, rfl⟩
  · intro z
    obtain ⟨p, hp, eq⟩ := (hu _).surjOn (h.period_mem'.2 hm)
    have gp := mem_of_apply (J := J) u' hu' (g.map_mem hp) <| by
      rw [e, eq, h.period_natural h', equiv_mem]; exact (Submodule.Quotient.mk_eq_zero _).1 z
    refine (key _ le_rfl (m := m) (fun z hz => ?_) (fun q hq _ => (equiv_mem (.ofBijective (LinearMap.lsmul _ M _) (h.bijective_lines q hq))).1) y).imp
      fun _ e => ⟨e.1, (Submodule.Quotient.mk_eq_zero _).2 e.2⟩
    obtain ⟨c, hc, z⟩ := (Mod.injOn_iff _).1 (fun x m => (i x m).1) z hz (Submodule.Quotient.mk p) ((Submodule.Quotient.mk_eq_zero _).2 gp)
    exact ⟨c, hc, by rw [← equiv_mem (h.period d), map_smul, ← eq, ← u.map_smulₛₗ]; exact apply_mem u ((Submodule.Quotient.mk_eq_zero _).1 z)⟩
  · obtain ⟨p, hp, eq⟩ := (hu' _).surjOn (h'.period_mem'.2 hm)
    let S := (Mod.modIdealMap f (J.map (R.toBase n).ring)).hom.range.comap (Submodule.mkQ _)
    have mem {m} : m ∈ S ↔ ∃ w, f w - m ∈ (J.map (R.toBase n).ring • ⊤ : Submodule _ M') :=
      (Submodule.mkQ_surjective _).exists.trans (exists_congr fun _ => Submodule.Quotient.eq _)
    refine key S (fun m h => mem.2 ⟨0, by simpa⟩) (m := m) (fun z hz => ?_) (fun q hq m hm => ?_) y
    · obtain ⟨c, hc, ⟨w⟩, z⟩ := (Mod.surjOn_iff _).1 (fun x m => (i x m).2) z hz (Submodule.Quotient.mk p)
      refine ⟨c, hc, mem.2 ⟨(h.period d).symm (u w), ?_⟩⟩
      rw [← equiv_mem (h'.period d), map_sub, ← h.period_natural h', LinearEquiv.apply_symm_apply, ← e, map_smul, ← eq, ← u'.map_smulₛₗ, ← map_sub]
      exact apply_mem u' ((Submodule.Quotient.eq _).1 z)
    · obtain ⟨w, hw⟩ := (h.bijective_lines q hq).2.exists.1 (mem.1 hm)
      rw [map_smul, ← smul_sub] at hw
      exact mem.2 ⟨w, (equiv_mem (.ofBijective (LinearMap.lsmul _ M' _) (h'.bijective_lines q hq))).1 hw⟩

end Roots

end RamanujanBound.Average
