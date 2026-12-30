import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Profile.Copies

open Discrete Discrete.PartitionProfile Function

noncomputable section
namespace FontaineMazurTheory.Release

variable {I J : Finset Site} {f f' : SampleSpace → SampleSpace} {g k : LocalPerm}

def ActsOn (I : Finset Site) (f : SampleSpace → SampleSpace) : Prop :=
  ∀ ω ω', f (I.piecewise ω ω') = I.piecewise (f ω) ω'

namespace ActsOn

theorem apply_of_notMem (h : ActsOn I f) (ω) {n} (hn : n ∉ I) : f ω n = ω n := by
  have same : I.piecewise ω ω = ω := funext fun _ => ite_self _
  simpa [hn, same] using congrFun (h ω ω) n

theorem congr (h : ActsOn I f) {ω ω' : SampleSpace} (eq : ∀ n ∈ I, ω n = ω' n) {n} (hn : n ∈ I) :
    f ω n = f ω' n := by
  have : I.piecewise ω ω' = ω' := funext fun n => by by_cases hn : n ∈ I <;> simp [hn, eq]
  simpa [hn, this] using (congrFun (h ω ω') n).symm

theorem of_apply (outside : ∀ ω, ∀ n ∉ I, f ω n = ω n)
    (inside : ∀ ω ω' : SampleSpace, (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, f ω n = f ω' n) :
    ActsOn I f := fun ω ω' => funext fun n => by
  by_cases hn : n ∈ I
  · simpa [hn] using inside _ _ (fun n hn => I.piecewise_eq_of_mem ω ω' hn) n hn
  · simp [hn, outside]

theorem mono (h : ActsOn I f) (le : I ⊆ J) : ActsOn J f := by
  refine .of_apply (fun ω n hn => h.apply_of_notMem ω fun mem => hn (le mem)) fun ω ω' eq n hn => ?_
  by_cases mem : n ∈ I
  · exact h.congr (fun n hn => eq n (le hn)) mem
  · rw [h.apply_of_notMem _ mem, h.apply_of_notMem _ mem, eq n hn]

theorem comp (h : ActsOn I f) (h' : ActsOn I f') : ActsOn I (f ∘ f') := fun ω ω' => by
  simp only [comp_apply, h' _ _, h _ _]

theorem comm (h : ActsOn I f) (h' : ActsOn J f') (disjoint : Disjoint I J) (ω) :
    f (f' ω) = f' (f ω) := funext fun n => by
  have left := Finset.disjoint_left.1 disjoint
  have right := Finset.disjoint_right.1 disjoint
  by_cases hI : n ∈ I
  · rw [h'.apply_of_notMem _ (left hI)]
    exact h.congr (fun n hn => h'.apply_of_notMem _ (left hn)) hI
  rw [h.apply_of_notMem _ hI]
  by_cases hJ : n ∈ J
  · exact h'.congr (fun n hn => (h.apply_of_notMem _ (right hn)).symm) hJ
  · rw [h'.apply_of_notMem _ hJ, h'.apply_of_notMem _ hJ, h.apply_of_notMem _ hI]

theorem relabel {e : ℕ ↪ ℕ} (h : ActsOn I f) (hg : RelabelsOn e I g) :
    ActsOn (I.map (relabelSite e)) fun ω => g.1 (f (g.1.symm ω)) := by
  obtain ⟨σ, moved, agree⟩ := hg
  have mem (n : Site) : (n.1, σ n.1 n.2) ∈ I.map (relabelSite e) ↔ n ∈ I := by
    refine ⟨fun h => ?_, fun h => Finset.mem_map.2 ⟨n, h, Prod.ext rfl (agree n h).symm⟩⟩
    obtain ⟨⟨q, l⟩, hm, eq⟩ := Finset.mem_map.1 h
    obtain ⟨rfl : q = n.1, snd : e l = _⟩ := Prod.mk.inj eq
    rwa [← show (n.1, l) = n from Prod.ext rfl ((σ _).injective ((agree _ hm).trans snd))]
  have key (ω ω' : SampleSpace) : g.1.symm ((I.map (relabelSite e)).piecewise ω ω') =
      I.piecewise (g.1.symm ω) (g.1.symm ω') := funext fun n => by
    simp only [moved, Finset.piecewise, mem]
  intro ω ω'
  rw [← Equiv.eq_symm_apply, key, key, h, Equiv.symm_apply_apply]

end ActsOn

theorem isLocalPermOn_iff {g : Equiv.Perm SampleSpace} : IsLocalPermOn g I ↔ ActsOn I g :=
  ⟨fun h => .of_apply h.1 fun _ _ eq n hn => congrFun (h.2 eq) ⟨n, hn⟩,
    fun h => ⟨fun ω _ => h.apply_of_notMem ω, fun _ _ eq => funext fun n => h.congr eq n.2⟩⟩

theorem mem_localPermsOn_iff : g ∈ localPermsOn I ↔ ActsOn I g.1 := isLocalPermOn_iff

theorem actsOn_updateFinset (w : Pattern I) : ActsOn I (updateFinset · I w) :=
  .of_apply (by simp +contextual [updateFinset]) (by simp +contextual [updateFinset])

def localPermsOff (I : Finset Site) : Subgroup LocalPerm where
  carrier := {g | ∃ J, Disjoint I J ∧ g ∈ localPermsOn J}
  one_mem' := ⟨∅, by simp, one_mem _⟩
  mul_mem' := fun ⟨J, hJ, hg⟩ ⟨J', hJ', hg'⟩ => ⟨J ∪ J', by simp [hJ, hJ'],
    mul_mem (localPermsOn_mono (by simp) hg) (localPermsOn_mono (by simp) hg')⟩
  inv_mem' := fun ⟨J, hJ, hg⟩ => ⟨J, hJ, inv_mem hg⟩

theorem mem_localPermsOff : g ∈ localPermsOff I ↔ ∃ J, Disjoint I J ∧ g ∈ localPermsOn J := .rfl

theorem localPermsOff_anti (le : I ⊆ J) : localPermsOff J ≤ localPermsOff I :=
  fun _ ⟨D, hD, hg⟩ => ⟨D, hD.mono_left le, hg⟩

theorem smul_pattern_of_off (hg : g ∈ localPermsOff I) : g • pattern I = pattern I :=
  hg.elim fun _ h => smul_eq_self_of_disjoint (dependsOn_pattern I) h.1.symm h.2

theorem commute_of_off (hk : k ∈ localPermsOn I) (hg : g ∈ localPermsOff I) : Commute k g :=
  hg.elim fun _ h => Subtype.ext <| Equiv.ext <|
    (mem_localPermsOn_iff.1 hk).comm (mem_localPermsOn_iff.1 h.2) h.1

theorem mem_localPermsOff_iff : g ∈ localPermsOff I ↔
    ∀ ω w, g.1 (updateFinset ω I w) = updateFinset (g.1 ω) I w := by
  refine ⟨fun ⟨J, hJ, hg⟩ ω w => ((actsOn_updateFinset w).comm (mem_localPermsOn_iff.1 hg) hJ ω).symm,
    fun h => ?_⟩
  obtain ⟨J, hg⟩ := g.exists_mem_localPermsOn
  rw [mem_localPermsOn_iff] at hg
  refine ⟨J \ I, Finset.disjoint_sdiff, mem_localPermsOn_iff.2 (.of_apply (fun ω n hn => ?_) ?_)⟩
  · by_cases hI : n ∈ I
    · have := congrFun (h ω (pattern I ω)) n
      rw [← eq_updateFinset_pattern fun _ _ => rfl] at this
      simpa [updateFinset, hI, pattern] using this
    · exact hg.apply_of_notMem ω fun hJ => hn (by simp [hJ, hI])
  · intro ω ω' eq n hn
    obtain ⟨hJ, hI⟩ := Finset.mem_sdiff.1 hn
    have := hg.congr (ω := updateFinset ω I 0) (ω' := updateFinset ω' I 0) (fun m hm => by
      by_cases hI : m ∈ I <;> simp [updateFinset, hI, eq m, hm]) hJ
    rw [h, h] at this
    simpa [updateFinset, hI] using this

theorem smul_profile_of_off {ξ : Site →₀ ℝ} (hk : k ∈ localPermsOn I) (inside : ξ.support ⊆ I)
    (hg : g ∈ localPermsOff I) : g • k • ofCoeffs ξ = k • ofCoeffs ξ := by
  have off (ω ω' : SampleSpace) :
      (∀ n ∉ I, ω n = ω' n) ↔ updateFinset ω I 0 = updateFinset ω' I 0 := by
    rw [funext_iff]
    exact forall_congr' fun n => by by_cases hn : n ∈ I <;> simp [updateFinset, hn]
  have read : g • k • pattern I = k • pattern I := by
    rw [smul_smul, ← (commute_of_off hk hg).eq, mul_smul, smul_pattern_of_off hg]
  have write : ∀ ω w, g.1.symm (updateFinset ω I w) = updateFinset (g.1.symm ω) I w :=
    mem_localPermsOff_iff.1 (inv_mem hg)
  refine PartitionProfile.ext (funext fun t => Setoid.ext fun ω ω' => ?_)
  show (k • ofCoeffs ξ) t (g.1.symm ω) (g.1.symm ω') ↔ _
  rw [smul_ofCoeffs_iff hk inside, smul_ofCoeffs_iff hk inside, off, off, ← write, ← write,
    g.1.symm.injective.eq_iff, show (k • pattern I) (g.1.symm ω) = _ from congrFun read ω,
    show (k • pattern I) (g.1.symm ω') = _ from congrFun read ω']

theorem eventually_smul_profile (x : PartitionProfile) :
    ∀ᶠ I in Filter.atTop, ∀ g ∈ localPermsOff I, g • x = x := by
  filter_upwards [x.eventually_exists_eq]
  rintro I ⟨k, hk, ξ, inside, rfl⟩ g hg
  exact smul_profile_of_off hk inside hg

def IsOn {α : Type*} [SMul (ℕ → LocalPerm) α] (I : Finset Site) (x : α) : Prop :=
  ∀ g : ℕ → LocalPerm, (∀ k, g k ∈ localPermsOff I) → g • x = x

theorem IsOn.mono {α : Type*} [SMul (ℕ → LocalPerm) α] {x : α} (h : IsOn I x) (le : I ⊆ J) :
    IsOn J x := fun g hg => h g fun k => localPermsOff_anti le (hg k)

end FontaineMazurTheory.Release
