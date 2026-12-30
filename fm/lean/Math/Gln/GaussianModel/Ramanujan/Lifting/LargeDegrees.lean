import Gln.GaussianModel.Ramanujan.Sheaf.Sections

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Variety Finset Function Filter

variable {k : Type} [CommRing k] {P : Variety k} {M N Q : P.Mod} {H : P.G → Prop} {h : P.G}

def far (h : P.G) : Filter P.G := ⨆ g, atTop.map fun n : ℕ => g + n • h

theorem eventually_far : (∀ᶠ a in far h, H a) ↔ ∀ g, ∀ᶠ n : ℕ in atTop, H (g + n • h) := by simp only [far, eventually_iSup, eventually_map]
theorem far_le_large (hh : P.Polarises h) : far h ≤ P.large := iSup_le hh.tendsto_large

theorem far_add (e : ∀ᶠ a in far h, H a) (d : P.G) : ∀ᶠ a in far h, H (a + d) :=
  eventually_far.2 fun g => by simpa only [add_right_comm] using eventually_far.1 e (g + d)

theorem far_sub (e : ∀ᶠ a in far h, H a) (d : P.G) : ∀ᶠ a in far h, H (a - d) := by simpa only [sub_eq_add_neg] using far_add e (-d)

theorem far_ray (e : ∀ᶠ a in far h, H a) : ∀ᶠ a in far h, ∀ j : ℕ, H (a + j • h) := eventually_far.2 fun g =>
  (eventually_forall_ge_atTop.2 (eventually_far.1 e g)).mono fun n e j => by simpa only [add_nsmul, add_assoc] using e (n + j) le_self_add

theorem mem_smul_iff {ι : Type} [Fintype ι] {b : P.G} (s : ι → P.Form) {m : M} (hm : m ∈ M.deg b) :
    m ∈ Ideal.span (.range fun i => (s i).val) • (⊤ : Submodule P.A M) ↔
      ∃ v : ι → M, (∀ i, v i ∈ M.deg (b - (s i).deg)) ∧ ∑ i, (s i).val • v i = m := by
  refine ⟨fun h => ?_, fun ⟨v, _, e⟩ => e ▸ sum_mem fun i _ => Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) trivial⟩
  obtain ⟨v, e⟩ : ∃ v : ι → M, ∑ i, (s i).val • v i = m := by
    refine Submodule.smul_induction_on h (fun x h n _ => ?_) fun _ _ ⟨v, a⟩ ⟨w, b⟩ => ⟨v + w, by simp [sum_add_distrib, a, b]⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
    exact ⟨(c · • n), by simp [sum_smul, smul_smul, mul_comm]⟩
  exact ⟨fun i => M.proj _ (v i), fun _ => M.proj_mem .., by simp only [← M.proj_smul (s _).mem, ← map_sum, e, M.proj_of_mem hm]⟩

structure Presents (f : M ⟶ N) (S : Submodule P.A M) (g : P.G) : Prop where
  onto : ∀ n ∈ N.deg g, ∃ m ∈ M.deg g, f m = n
  ker : ∀ m ∈ M.deg g, f m = 0 ↔ m ∈ S

variable [P.Projective] {f : M ⟶ N} {S : Submodule P.A M}

theorem presents_comp (J : Ideal P.A) [P.Homog J] {u : N ⟶ Q} (e : ∀ᶠ g in far h, Presents f ⊥ g) (e' : ∀ᶠ g in far h, Presents u (J • ⊤) g) :
    ∀ᶠ g in far h, Presents (f ≫ u) (J • ⊤) g := by
  obtain ⟨_, s, rfl⟩ := exists_forms (IsNoetherian.noetherian J)
  filter_upwards [e, e', eventually_all.2 fun i => far_sub e (s i).deg] with g a b c
  refine ⟨fun n hn => ?_, fun m hm => (b.ker _ (f.map_mem hm)).trans ⟨fun z => ?_, fun z => Submodule.smul_top_le_comap_smul_top _ f.hom z⟩⟩
  · obtain ⟨m, hm, rfl⟩ := b.onto n hn
    exact (a.onto m hm).imp fun _ => .imp_right (congrArg u.hom)
  · obtain ⟨v, hv, z⟩ := (mem_smul_iff s (f.map_mem hm)).1 z
    choose w hw e using fun i => (c i).onto _ (hv i)
    exact (mem_smul_iff s hm).2 ⟨w, hw, sub_eq_zero.1 <|
      (a.ker _ (sub_mem (sum_mem fun i _ => M.smul_mem' (s i).mem (hw i)) hm)).1 (by simp [e, z])⟩

variable (hh : P.Ample h)
include hh

theorem mem_of_far {T : Submodule P.A M} [M.Homog S] (e : ∀ᶠ g in far h, ∀ m ∈ M.deg g, m ∈ S → m ∈ T) (x : P.Point) {m} (hm : m ∈ S) :
    ∃ s : P.Form, s.val ∉ x.ideal ∧ s.val • m ∈ T := by
  rw [← M.sum_proj m]
  refine sum_induction _ (fun m : M => ∃ s : P.Form, s.val ∉ x.ideal ∧ s.val • m ∈ T)
    (fun m n ⟨a, a', u⟩ ⟨b, b', v⟩ => ⟨a * b, x.isPrime.mul_notMem a' b', ?_⟩) ⟨1, x.ideal.one_notMem, by simp⟩ fun g _ => ?_
  · rw [smul_add, Form.val_mul, mul_smul, mul_smul, smul_comm]; exact add_mem (T.smul_mem _ u) (T.smul_mem _ v)
  · obtain ⟨n, l, gen⟩ := ((eventually_far.1 e g).and hh.generated).exists
    obtain ⟨a, d, z⟩ := gen x
    exact ⟨⟨_, a, d⟩, z, l _ (M.smul_mem' d (M.proj_mem ..)) (S.smul_mem _ (M.proj_mem_of_mem hm g))⟩

theorem injOn_of_far (e : ∀ᶠ g in far h, ∀ m ∈ M.deg g, f m = 0 → m = 0) : P.InjOn .univ f.hom :=
  injOn_iff.2 fun x _ _ z => (mem_of_far hh (S := f.hom.ker) (T := ⊥) e x z).elim fun _ h => ⟨_, h⟩

theorem surjOn_of_far (e : ∀ᶠ g in far h, ∀ n ∈ N.deg g, ∃ m, f m = n) : P.SurjOn .univ f.hom := surjOn_iff.2 fun x _ n =>
  (mem_of_far hh (S := ⊤) (T := f.hom.range) (m := n) (e.mono fun _ h m d _ => h m d) x trivial).elim fun _ h => ⟨_, h⟩

theorem surjOn_of_presents (e : ∀ᶠ g in far h, Presents f S g) : P.SurjOn .univ f.hom :=
  surjOn_of_far hh (e.mono fun _ p n d => (p.onto n d).imp fun _ => And.right)

theorem isoOn_of_presents (e : ∀ᶠ g in far h, Presents f ⊥ g) : P.IsoOn .univ f.hom :=
  .mk (injOn_of_far hh (e.mono fun _ p m d => (p.ker m d).1)) (surjOn_of_presents hh e)

theorem exists_compare {u : M ⟶ Q} (sat : P.SaturatedOn .univ Q) (e : ∀ᶠ g in far h, Presents f S g) (e' : ∀ᶠ g in far h, Presents u S g) :
    ∃ v : N ⟶ Q, (∀ m, v (f m) = u m) ∧ ∀ᶠ g in far h, Presents v ⊥ g := by
  obtain ⟨w, hw⟩ := Mod.exists_desc u (Mod.toImage_surjective f) fun m z => sat.eq_zero fun x _ =>
    (mem_of_far hh (S := f.hom.ker) (T := u.hom.ker) ((e.and e').mono fun _ p m d z => (p.2.ker m d).2 ((p.1.ker m d).1 z)) x
      (congrArg Subtype.val z)).imp fun _ => .imp_right fun z => (map_smul ..).symm.trans z
  obtain ⟨v, hv⟩ := sat.exists_hom (f := N.incl f.hom.range)
    (.mk (.of_injective Subtype.val_injective) (.of_comp (f := (Mod.toImage f).hom) (surjOn_of_presents hh e))) w
  replace hv (m) : v (f m) = u m := (hv (Mod.toImage f m)).trans congr($hw m)
  refine ⟨v, hv, (e.and e').mono fun g ⟨a, b⟩ => ⟨fun n i => ?_, fun n i => ?_⟩⟩
  · obtain ⟨m, d, rfl⟩ := b.onto n i
    exact ⟨_, f.map_mem d, hv m⟩
  · obtain ⟨m, d, rfl⟩ := a.onto n i
    rw [hv, b.ker m d, ← a.ker m d]; rfl

end RamanujanBound.Lift
