import Gln.GaussianModel.Ramanujan.Laminations.Theta.LocalExactness

namespace RamanujanBound

open CategoryTheory Limits GrMod Variety Filter

variable {k K : Type} [Field k] [Field K] {X Y : Variety k} [IsNoetherianRing Y.A] {Z : Set Y.Point}

theorem Variety.SaturatedOn.of_solves {J : Type} {N : J → Y.Mod} (h : ∀ j, Y.SaturatedOn Z (N j)) {M : Y.Mod}
    (H : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (p : ι → Y.G) (q : κ → Y.G) (r : μ → Y.G) (f : ι → κ → Y.A) (g : κ → μ → Y.A),
      (∀ j, (N j).Solves q f g) → (∀ i j, f i j ∈ Y.deg (q j - p i)) → (∀ j l, g j l ∈ Y.deg (r l - q j)) → M.Solves q f g) : Y.SaturatedOn Z M := by
  classical
  have inj {ι : Type} [Fintype ι] {s : ι → Y.Form} (av : Y.Avoids Z s) a :=
    H Empty.elim (fun _ : Unit => a) (fun i => (s i).deg + a) (fun _ _ => 0) (fun _ i => (s i).val)
      (fun j m _ e => ⟨0, fun _ => (h j).cancel av fun i => by simpa using (e i).symm⟩) (by simp) fun _ i => by simpa using (s i).mem
  have sum {ι : Type} [Fintype ι] (s : ι → Y.Form) (M : Y.Mod) (m : ι → M) (l : ι × ι) :
      ∑ i, ((if i = l.2 then (s l.1).val else 0) - if i = l.1 then (s l.2).val else 0) • m i = (s l.1).val • m l.2 - (s l.2).val • m l.1 := by
    simp [sub_smul, ite_smul]
  have glue {ι : Type} [Fintype ι] {s : ι → Y.Form} (av : Y.Avoids Z s) a :=
    H (fun _ : Unit => a) (fun i => (s i).deg + a) (fun l : ι × ι => (s l.1).deg + (s l.2).deg + a) (fun _ i => (s i).val)
      (fun i l => (if i = l.2 then (s l.1).val else 0) - if i = l.1 then (s l.2).val else 0)
      (fun j m _ e => let ⟨n, c⟩ := (h j).glue s m av fun i j => sub_eq_zero.1 ((sum s _ m (i, j)).symm.trans (e _)); ⟨fun _ => n, by simpa⟩)
      (fun _ i => by simpa using (s i).mem) fun i l => by apply sub_mem <;> split_ifs with e <;> simp [e, Form.mem]
  have zero {m : M} (e : ∀ x ∈ Z, ∃ s : Y.Form, s.val ∉ x.ideal ∧ s.val • m = 0) : m = 0 := by
    obtain ⟨t, av⟩ := Avoids.exists_finset (s := fun s : {s : Y.Form // s.val • m = 0} => s.1) fun x hx => let ⟨s, a, b⟩ := e x hx; ⟨⟨s, b⟩, a⟩
    refine M.mem_of_proj_mem (S := ⊥) fun a => ?_
    simpa [eq_comm] using inj av a (fun _ => M.proj a m) (by simp) fun i => by simp [← M.proj_add_smul i.1.1.mem, i.1.2]
  refine ⟨zero, fun {ι} _ s m av e => ?_⟩
  have := Fintype.ofFinite ι
  choose n hn using fun a => glue av a (fun i => M.proj ((s i).deg + a) (m i)) (by simp) fun l => by
    rw [sum, ← M.proj_add_smul (s _).mem, ← M.proj_add_smul (s _).mem, e, add_left_comm, sub_self]
  simp only [Fintype.sum_unique] at hn
  refine ⟨∑ a ∈ Finset.univ.biUnion fun i => (M.degrees (m i)).image (· - (s i).deg), n a default, fun i => ?_⟩
  simp only [Finset.smul_sum, hn]
  rw [← Finset.sum_image (f := fun a => M.proj a (m i)) (add_right_injective (s i).deg).injOn]
  refine (Finset.sum_subset (fun a ha => ?_) (by simp +contextual)).symm.trans (M.sum_proj _)
  exact Finset.mem_image.2 ⟨_, Finset.mem_biUnion.2 ⟨i, by simp, Finset.mem_image_of_mem _ ha⟩, by simp⟩

theorem GrMod.solves_family {J : Type} {𝒰 : Ultrafilter J} {D : J → Type} [∀ j, SmallCategory (D j)] [∀ j, Abelian (D j)] [∀ j, SemiLength (D j)]
    {E : X.Sheaf (BddFamily 𝒰 D)} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (p : ι → X.G) (q : κ → X.G) (r : μ → X.G) (f : ι → κ → X.A)
    (g : κ → μ → X.A) (h : ∀ j, (E.map (BddFamily.eval 𝒰 D j)).el.Solves q f g) (hf : ∀ i j, f i j ∈ X.deg (q j - p i))
    (hg : ∀ j l, g j l ∈ X.deg (r l - q j)) : E.el.Solves q f g := by
  rw [solves_iff _ hf hg, implies_iff, Functor.map_eq_zero_iff]
  refine BddFamily.hom_ext fun j => (FreydMitchellEmbedding (D j)).map_eq_zero_iff.1 ?_
  have := comp_preservesFiniteLimits (BddFamily.eval 𝒰 D j) (FreydMitchellEmbedding (D j))
  have := comp_preservesFiniteColimits (BddFamily.eval 𝒰 D j) (FreydMitchellEmbedding (D j))
  exact (implies_iff (BddFamily.eval 𝒰 D j ⋙ FreydMitchellEmbedding (D j)) _ _).1 ((solves_iff (E := E.map (BddFamily.eval 𝒰 D j)) (FreydMitchellEmbedding _) hf hg).1 (h j))

theorem Variety.Frames.saturated_theta {p : ℕ} [Fact p.Prime] {I : Ideal X.A} (F : X.Frames p I) (f : Variety.Map Y X) {D : LenCat K} {D' : ℕ → LenCat K}
    (T : ∀ n, LenFunctor K D (D' n) (((p : ℝ) ^ n) ^ X.dim)⁻¹) {M : Y.Sheaf D} (h : Y.SaturatedOn Z M.el) : Y.SaturatedOn Z ((F.theta f T).obj M).el :=
  saturated_mod (E := F.family f T M) (.of_solves (fun n => ((F.level n 0).system f).saturated (saturated_mod h (T n).toFunctor (FreydMitchellEmbedding _)))
    (solves_family (E := F.family f T M))) (NullSerreQuotient.Q _) (FreydMitchellEmbedding _)

end RamanujanBound
