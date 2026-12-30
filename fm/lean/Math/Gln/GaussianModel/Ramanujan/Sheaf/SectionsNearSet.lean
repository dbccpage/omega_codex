import Gln.GaussianModel.Ramanujan.Sheaf.Regular
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces

namespace RamanujanBound
open CategoryTheory Limits Function Variety
noncomputable section

variable {k : Type} [CommRing k] {X : Variety k} {Z : Set X.Point}

namespace Variety

theorem SaturatedOn.of_parts (M : X.Mod) (zero : ∀ a, ∀ m ∈ M.deg a, (∀ x ∈ Z, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m = 0) → m = 0)
    (glue : ∀ {ι : Type} [Finite ι] (s : ι → X.Form) (m : ι → M) a, X.Avoids Z s → (∀ i, m i ∈ M.deg ((s i).deg + a)) →
      (∀ i j, (s i).val • m j = (s j).val • m i) → ∃ n, ∀ i, (s i).val • n = m i) : X.SaturatedOn Z M := by
  refine ⟨fun {m} e => M.mem_of_proj_mem (S := ⊥) fun a => zero a _ (by simp) fun x hx =>
    (e x hx).imp fun s c => ⟨c.1, by simp [← M.proj_add_smul s.mem, c.2]⟩, fun {ι} _ s m av e => ?_⟩
  have := Fintype.ofFinite ι
  choose n hn using fun a => glue s (fun i => M.proj ((s i).deg + a) (m i)) a av (by simp) fun i j => by
    rw [← M.proj_add_smul (s _).mem, ← M.proj_add_smul (s _).mem, e, add_left_comm]
  refine ⟨∑ a ∈ Finset.univ.biUnion fun i => (M.degrees (m i)).image (· - (s i).deg), n a, fun i => ?_⟩
  simp only [Finset.smul_sum, hn]
  rw [← Finset.sum_image (f := fun a => M.proj a (m i)) (add_right_injective (s i).deg).injOn]
  refine (Finset.sum_subset (fun a ha => ?_) (by simp +contextual)).symm.trans (M.sum_proj _)
  exact Finset.mem_image.2 ⟨_, Finset.mem_biUnion.2 ⟨i, by simp, Finset.mem_image_of_mem _ ha⟩, by simp⟩

variable {P : Type} [AddCommGroup P] [Module X.A P]

theorem SaturatedOn.of_killed [IsNoetherianRing X.A] (h : X.SaturatedOn .univ P) (I : Ideal X.A) [X.Homog I] (kill : ∀ a ∈ I, ∀ p : P, a • p = 0)
    (l : X.zeros I ⊆ Z) : X.SaturatedOn Z P := by
  have out x (n : x ∉ Z) : ∃ s : X.Form, s.val ∈ I ∧ s.val ∉ x.ideal := exists_form fun z => n (l z)
  refine ⟨fun e => h.eq_zero fun x _ => (em _).elim (e x) fun n => (out x n).imp fun _ c => ⟨c.2, kill _ c.1 _⟩, fun s m av e => ?_⟩
  refine (h.glue' (Sum.elim s fun t : {t : X.Form // t.val ∈ I} => t.1) (Sum.elim m 0) (fun x _ => ?_) ?_).imp fun n c i => c (.inl i)
  · by_cases n : x ∈ Z
    · obtain ⟨i, c⟩ := av x n; exact ⟨.inl i, c⟩
    · obtain ⟨t, a, b⟩ := out x n; exact ⟨.inr ⟨t, a⟩, b⟩
  · rintro (i | ⟨i, a⟩) (j | ⟨j, b⟩)
    exacts [e i j, by simp [kill _ b], by simp [kill _ a], by simp]

variable {M : X.Mod}

section
variable [Module k P] [IsScalarTower k X.A P] (Z) (j : M →ₗ[X.A] P)

def Mod.fractions (a : X.G) : Submodule k P where
  carrier := {p | ∀ x ∈ Z, ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m ∈ M.deg (s.deg + a), j m = s.val • p}
  zero_mem' x _ := ⟨1, x.ideal.one_notMem, 0, zero_mem _, by simp⟩
  add_mem' h h' x z := by
    obtain ⟨s, n, m, d, e⟩ := h x z
    obtain ⟨t, n', m', d', e'⟩ := h' x z
    exact ⟨s * t, x.isPrime.mul_notMem n n', t.val • m + s.val • m',
      add_mem (M.smul_mem' t.mem d (by simp; abel)) (M.smul_mem' s.mem d' (by simp; abel)), by simp [e, e']; module⟩
  smul_mem' c _ h x z := let ⟨s, n, m, d, e⟩ := h x z; ⟨s, n, c • m, Submodule.smul_mem _ c d, by rw [j.map_smul_of_tower, e, smul_comm]⟩

def Mod.fractionParts : X.Parts fun a => Mod.fractions Z j a where
  act e := .mk₂ k (fun c p => ⟨c.1 • p.1, fun x z => let ⟨s, n, m, d, f⟩ := p.2 x z
      ⟨s, n, c.1 • m, M.smul_mem' c.2 d (by rw [← e]; abel), by rw [map_smul, f, smul_comm]⟩⟩)
    (fun _ _ _ => Subtype.ext (add_smul ..)) (fun a c p => Subtype.ext (smul_assoc a c.1 p.1)) (fun _ _ _ => Subtype.ext (smul_add ..))
    fun a c p => Subtype.ext (smul_comm c.1 a p.1)
  one_act _ := Subtype.ext (one_smul X.A _)
  mul_act _ _ a b p := Subtype.ext (mul_smul a.1 b.1 p.1)

private theorem exists_aux (h : X.SaturatedOn Z P) (i : ∀ x ∈ Z, ∀ m, j m = 0 → ∃ a ∉ x.ideal, a • m = 0) :
    ∃ (N : X.Mod) (f : M ⟶ N), X.SaturatedOn Z N ∧ X.IsoOn Z f.hom := by
  obtain ⟨N, f, o, inj, rg, sm, hf⟩ : ∃ (N : X.Mod) (f : M ⟶ N) (o : ∀ a, Mod.fractions Z j a →ₗ[k] N), (∀ a, Function.Injective (o a)) ∧
      (∀ {a n}, n ∈ N.deg a → ∃ p, o a p = n) ∧ (∀ (s : X.Form) {a b} p, s.deg + a = b → ∃ q, s.val • o a p = o b q ∧ q.1 = s.val • p.1) ∧
      ∀ {a m}, m ∈ M.deg a → ∃ p, f m = o a p ∧ p.1 = j m := by
    let Q := Mod.fractionParts Z j
    exact ⟨.ofParts Q, Q.lift M (fun a => .mk' (fun m => ⟨j m, fun x _ => ⟨1, x.ideal.one_notMem, m, by simp, by simp⟩⟩) fun _ _ => Subtype.ext (j.map_add ..))
      fun _ _ _ _ => Subtype.ext (j.map_smul ..), Q.of, Q.of_injective, id, fun s _ _ p e => ⟨_, Q.smul_of e s.mem p, rfl⟩,
      fun d => ⟨_, Q.lift_apply _ _ d, rfl⟩⟩
  refine ⟨N, f, .of_parts N (fun a n d e => ?_) fun s n a av d e => ?_, .mk (Mod.injOn_of_deg f fun x z a m d e => ?_) (Mod.surjOn_of_deg f fun x z a n d => ?_)⟩
  · obtain ⟨p, rfl⟩ := rg d
    refine (map_eq_zero_iff _ (inj a)).2 (Subtype.ext (h.eq_zero fun x z => (e x z).imp fun s c => ⟨c.1, ?_⟩))
    obtain ⟨q, a, b⟩ := sm s p rfl
    simp [← b, (map_eq_zero_iff _ (inj _)).1 (a.symm.trans c.2)]
  · choose p hp using fun i => rg (d i)
    obtain ⟨q, hq⟩ := h.glue s (fun i => (p i).1) av fun i l => by
      obtain ⟨q, u, v⟩ := sm (s i) (p l) rfl
      obtain ⟨q', u', v'⟩ := sm (s l) (p i) (add_left_comm ..)
      rw [← v, ← v', inj _ (show o _ q = o _ q' by rw [← u, ← u', hp, hp, e])]
    have m : q ∈ Mod.fractions Z j a := fun x z => by
      obtain ⟨i, n⟩ := av x z
      obtain ⟨t, n', m, d, e⟩ := (p i).2 x z
      exact ⟨t * s i, x.isPrime.mul_notMem n' n, m, by simpa [add_assoc], by simp [e, mul_smul, hq]⟩
    refine ⟨o a ⟨q, m⟩, fun i => ?_⟩
    obtain ⟨r, u, v⟩ := sm (s i) ⟨q, m⟩ rfl
    rw [u, Subtype.ext (v.trans (hq i)), hp]
  · obtain ⟨p, u, v⟩ := hf d
    exact i x z m (by simp [← v, (map_eq_zero_iff _ (inj _)).1 (u.symm.trans e)])
  · obtain ⟨p, rfl⟩ := rg d
    obtain ⟨s, n, m, d, e⟩ := p.2 x z
    obtain ⟨q, u, v⟩ := sm s p rfl
    obtain ⟨q', u', v'⟩ := hf d
    exact ⟨_, n, m, by rw [u, u', Subtype.ext (v'.trans (e.trans v.symm))]⟩
end

variable (M Z) in
theorem Mod.exists_saturation : ∃ (N : X.Mod) (f : M ⟶ N), X.SaturatedOn Z N ∧ X.IsoOn Z f.hom := by
  have u (x : X.Point) {a} (n : a ∉ x.ideal) : Bijective fun m : x.Stalk M => a • m :=
    (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap x.ideal.primeCompl M) (⟨a, n⟩ : x.ideal.primeCompl))
  refine exists_aux Z (P := ∀ x : Z, x.1.Stalk M) (.pi fun _ => LocalizedModule.mkLinearMap ..) ⟨fun e => funext fun x => ?_, fun s m av e => ?_⟩
    fun x z m e => ?_
  · obtain ⟨s, n, e⟩ := e x x.2
    exact (u x n).1 ((congrFun e x).trans (smul_zero _).symm)
  · choose i n using fun x : Z => av x x.2
    choose p hp using fun x : Z => (u x (n x)).2 (m (i x) x)
    exact ⟨p, fun j => funext fun x => (u x (n x)).1 
      ((smul_comm (s (i x)).val (s j).val (p x)).trans ((congrArg _ (hp x)).trans (congrFun (e j (i x)) x)))⟩
  · obtain ⟨a, e⟩ := (IsLocalizedModule.eq_zero_iff x.ideal.primeCompl (LocalizedModule.mkLinearMap x.ideal.primeCompl M)).1 (congrFun e ⟨x, z⟩)
    exact ⟨a, a.2, e⟩

end Variety

variable {C : Type} [SmallCategory C] [Abelian C]

theorem Definable.quotient {M N : Type} [AddCommGroup M] [AddCommGroup N] {ρ : FreydMitchellRing C → M → M} {ρ' : FreydMitchellRing C → N → N} {S : Set M}
    (h : Definable ρ S) (u : M →+ N) (k : Definable ρ {m ∈ S | u m = 0}) (e : ∀ r m, u (ρ r m) = ρ' r (u m)) : Definable ρ' (u '' S) := by
  obtain ⟨W, φ, i, rfl, c⟩ := h
  obtain ⟨K, ψ, -, r, d⟩ := k
  obtain ⟨f, hf⟩ := exists_hom_of_range ψ i (fun w => (r.le ⟨w, rfl⟩).1) d c
  have x : Function.Exact ((FreydMitchellEmbedding C).map f) ((FreydMitchellEmbedding C).map (cokernel.π f)) := exact_map_elements _ (ShortComplex.exact_cokernel f)
  have z w : (FreydMitchellEmbedding C).map (cokernel.π f) w = 0 ↔ u (φ w) = 0 := (x w).trans
    ⟨by rintro ⟨w, rfl⟩; rw [hf]; exact (r.le ⟨w, rfl⟩).2, fun h => (r.ge ⟨⟨w, rfl⟩, h⟩).imp fun _ e => i ((hf _).trans e)⟩
  have s := (epi_iff_elements (FreydMitchellEmbedding C) (cokernel.π f)).1 inferInstance
  obtain ⟨v, hv⟩ : ∃ v : (FreydMitchellEmbedding C).obj (cokernel f) →+ N, ∀ w, v ((FreydMitchellEmbedding C).map (cokernel.π f) w) = u (φ w) :=
    ⟨((FreydMitchellEmbedding C).map (cokernel.π f)).hom.toAddMonoidHom.liftOfSurjective s ⟨u.comp φ, fun w => (z w).1⟩, fun w =>
      AddMonoidHom.liftOfRightInverse_comp_apply ((FreydMitchellEmbedding C).map (cokernel.π f)).hom.toAddMonoidHom ..⟩
  refine ⟨_, v, (injective_iff_map_eq_zero v).2 (s.forall.2 (by simp [hv, z])), ?_, fun r => s.forall.2 fun w => ?_⟩
  · ext; simp [s.exists, hv]
  · rw [← map_smul, hv, hv, c, e]

theorem GrMod.hasSat_of_bounded [IsNoetherianRing X.A] {E : X.Sheaf C} {N : X.Mod} (f : E.el ⟶ N) (sat : X.SaturatedOn Z N)
    (h : ∀ a, ∀ x ∈ Z, ∃ s : X.Form, s.val ∉ x.ideal ∧ (∀ m ∈ E.el.deg a, f m = 0 → s.val • m = 0) ∧ ∀ n ∈ N.deg a, ∃ m, f m = s.val • n) :
    HasSat Z E := by
  have i : X.IsoOn Z f.hom := .mk (Mod.injOn_of_deg _ fun x hx a m hm e => let ⟨_, n, p, _⟩ := h a x hx; ⟨_, n, p m hm e⟩)
    (Mod.surjOn_of_deg _ fun x hx a m hm => let ⟨_, n, _, p⟩ := h a x hx; ⟨_, n, p m hm⟩)
  choose ρ c using fun r => sat.exists_hom i (E.op (FreydMitchellEmbedding C) r ≫ f)
  have fin a : ∃ (ι : Type) (_ : Fintype ι) (s : ι → X.Form), X.Avoids Z s ∧
      ∀ i, (∀ m ∈ E.el.deg a, f m = 0 → (s i).val • m = 0) ∧ ∀ n ∈ N.deg a, ∃ m, f m = (s i).val • n := by
    choose s n p using fun x : Z => h a x x.2
    obtain ⟨t, av⟩ := Avoids.exists_finset (s := s) fun x z => ⟨⟨x, z⟩, n ⟨x, z⟩⟩
    exact ⟨t, inferInstance, _, av, fun _ => p _⟩
  have d a : Definable (fun r => ρ r) (f '' E.el.deg a) := by
    obtain ⟨ι, _, s, av, p⟩ := fin a
    refine (E.definable a).quotient f.hom.toAddMonoidHom ?_ fun r m => (c r m).symm
    refine Definable.of_kernel (ι := Unit) ((E.el.deg a).toAddSubgroup ⊓ f.hom.ker.toAddSubgroup) (fun _ => E.definable a)
      (fun i => E.definable ((s i).deg + a)) (fun _ => .id _) (fun _ i => DistribSMul.toAddMonoidHom _ (s i).val)
      (fun r m h => ⟨(E.op _ r).map_mem h.1, (c r m).symm.trans (by rw [h.2, map_zero])⟩) (by simp) (by simp) (fun _ i _ => E.el.smul_mem (s i).mem)
      (by simp) fun n => ⟨fun ⟨m, h, e⟩ => ?_, fun ⟨h, e⟩ => ⟨n (), ⟨h _, sat.cancel av fun i => ?_⟩, fun _ => rfl⟩⟩
    · simpa [← e] using ⟨h.1, fun i => (p i).1 m h.1 h.2⟩
    · simpa using congrArg f (e i)
  obtain ⟨F, e, b, eq⟩ := exists_sheaf N (fun r => (ρ r).hom) fun a => by
    obtain ⟨ι, _, s, av, p⟩ := fin a
    refine definable_of_forms sat ρ av (t := fun _ : Unit => 1) (fun x _ => ⟨(), x.ideal.one_notMem⟩) a (fun i => d ((s i).deg + a))
      (fun l => d ((s l.1).deg + (s l.2.1).deg + a)) (fun _ => Set.image_subset_iff.2 fun _ => f.map_mem)
      (fun i n hn => Mod.exists_preimage f (N.smul_mem (s i).mem hn) ((p i).2 n hn)) ?_
    rintro i j - _ ⟨m, hm, rfl⟩
    exact ⟨⟨_, E.el.smul_mem' (s j).mem hm, by simp⟩, _, E.el.smul_mem' (s j).mem hm, by simp⟩
  obtain ⟨u, rfl⟩ := Mod.exists_lift f b.1 fun _ => b.2 _
  refine ⟨F, ofElementMap u fun r m => b.1 ((c r m).symm.trans (eq r _).symm), sat.of_equiv (.ofBijective e.hom b), fun a x z => (h a x z).imp fun s ⟨n, p, q⟩ => ?_⟩
  simp only [Hom.el, modMap_ofEl]
  exact ⟨n, fun m hm z => p m hm (by simp [z]), fun n hn => (q _ (e.map_mem hn)).imp fun m p => b.1 (by simpa using p)⟩

end
end RamanujanBound
