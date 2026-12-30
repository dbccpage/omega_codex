import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Profile.Copies

noncomputable section

open Function Discrete Filter

namespace FontaineMazurTheory

variable (f f' : ℕ ↪ ℕ) {D : Finset Site} {g k : LocalPerm}

def pushFun (g : SampleSpace → SampleSpace) (ω : SampleSpace) : SampleSpace := fun n =>
  extend (γ := ZMod n.1) f (fun m => g (relabel f ω) (n.1, m)) (fun l => ω (n.1, l)) n.2

theorem relabel_pushFun (g ω) : relabel f (pushFun f g ω) = g (relabel f ω) :=
  funext fun n => f.injective.extend_apply (γ := ZMod n.1) (fun m => g (relabel f ω) (n.1, m))
    (fun l => ω (n.1, l)) n.2

theorem pushFun_of_notMem (g ω) {n : Site} (h : n.2 ∉ Set.range f) : pushFun f g ω n = ω n :=
  extend_apply' (γ := ZMod n.1) _ _ _ h

theorem eq_of_relabel_eq {ω ω' : SampleSpace} (h : relabel f ω = relabel f ω')
    (h' : ∀ n : Site, n.2 ∉ Set.range f → ω n = ω' n) : ω = ω' := by
  funext ⟨q, l⟩
  by_cases hl : l ∈ Set.range f
  · obtain ⟨m, rfl⟩ := hl
    exact congrFun h (q, m)
  · exact h' _ hl

def pushEnd : Equiv.Perm SampleSpace →* Function.End SampleSpace where
  toFun g := pushFun f g
  map_one' := funext fun ω => eq_of_relabel_eq f (relabel_pushFun ..) fun _ => pushFun_of_notMem f _ ω
  map_mul' g k := funext fun ω => by
    change pushFun f _ ω = pushFun f g (pushFun f k ω)
    refine eq_of_relabel_eq f ?_ fun n hn => ?_
    · simp only [relabel_pushFun, Equiv.Perm.mul_apply]
    · simp only [pushFun_of_notMem f _ _ hn]

theorem isLocalPermOn_pushEnd (hg : g ∈ localPermsOn D) :
    IsLocalPermOn ((pushEnd f).toHomPerm g.1) (D.map (relabelSite f)) where
  apply_of_notMem ω := by
    rintro ⟨q, l⟩ hn
    by_cases hl : l ∈ Set.range f
    · obtain ⟨m, rfl⟩ := hl
      exact (congrFun (relabel_pushFun f g.1 ω) (q, m)).trans
        (hg.1 _ _ fun h => hn (Finset.mem_map_of_mem _ h))
    · exact pushFun_of_notMem f _ ω hl
  dependsOn ω ω' h := by
    funext ⟨n, hn⟩
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hn
    change relabel f (pushFun f g.1 ω) m = relabel f (pushFun f g.1 ω') m
    rw [relabel_pushFun, relabel_pushFun]
    exact congrFun (hg.2 (x := relabel f ω) (y := relabel f ω')
      fun i hi => h _ (Finset.mem_map_of_mem _ hi)) ⟨m, hm⟩

def pushPerm : LocalPerm →* LocalPerm :=
  ((pushEnd f).toHomPerm.comp localPerms.subtype).codRestrict _ fun g =>
    let ⟨_, h⟩ := LocalPerm.exists_mem_localPermsOn g
    ⟨_, isLocalPermOn_pushEnd f h⟩

theorem pushPerm_mem (hg : g ∈ localPermsOn D) : pushPerm f g ∈ localPermsOn (D.map (relabelSite f)) :=
  isLocalPermOn_pushEnd f hg

theorem relabel_pushPerm (g ω) : relabel f ((pushPerm f g).1 ω) = g.1 (relabel f ω) :=
  relabel_pushFun f g.1 ω

theorem pushPerm_of_notMem (g ω) {n : Site} (h : n.2 ∉ Set.range f) : (pushPerm f g).1 ω n = ω n :=
  pushFun_of_notMem f g.1 ω h

theorem eq_pushPerm (h : ∀ ω, relabel f (k.1 ω) = g.1 (relabel f ω))
    (h' : ∀ ω (n : Site), n.2 ∉ Set.range f → k.1 ω n = ω n) : k = pushPerm f g :=
  Subtype.ext <| Equiv.ext fun ω => eq_of_relabel_eq f (by rw [h, relabel_pushPerm])
    fun n hn => by rw [h' ω n hn, pushPerm_of_notMem f _ _ hn]

@[simp] theorem pushPerm_refl (g) : pushPerm (.refl ℕ) g = g :=
  (eq_pushPerm _ (fun _ => rfl) fun _ n h => (h ⟨n.2, rfl⟩).elim).symm

theorem pushPerm_pushPerm (g) : pushPerm f' (pushPerm f g) = pushPerm (f.trans f') g := by
  refine eq_pushPerm _ (fun ω => ?_) fun ω ⟨q, l⟩ hn => ?_
  · change relabel f (relabel f' _) = g.1 (relabel f (relabel f' ω))
    rw [relabel_pushPerm, relabel_pushPerm]
  · by_cases hl : l ∈ Set.range f'
    · obtain ⟨m, rfl⟩ := hl
      exact (congrFun (relabel_pushPerm f' _ ω) (q, m)).trans
        (pushPerm_of_notMem f _ _ fun ⟨i, hi⟩ => hn ⟨i, congrArg f' hi⟩)
    · exact pushPerm_of_notMem f' _ _ hl

variable {f f'}

theorem relabel_pushPerm_of_ne (h : ∀ m n, f m ≠ f' n) (g ω) :
    relabel f' ((pushPerm f g).1 ω) = relabel f' ω :=
  funext fun n => pushPerm_of_notMem f g ω fun ⟨m, hm⟩ => h m n.2 hm

theorem commute_pushPerm (h : ∀ m n, f m ≠ f' n) (g k) : Commute (pushPerm f g) (pushPerm f' k) := by
  refine Subtype.ext <| Equiv.ext fun ω => ?_
  change (pushPerm f g).1 ((pushPerm f' k).1 ω) = (pushPerm f' k).1 ((pushPerm f g).1 ω)
  refine eq_of_relabel_eq f ?_ fun ⟨q, l⟩ hn => ?_
  · simp only [relabel_pushPerm, relabel_pushPerm_of_ne fun m n => (h n m).symm]
  · rw [pushPerm_of_notMem f _ _ hn]
    by_cases hl : l ∈ Set.range f'
    · obtain ⟨m, rfl⟩ := hl
      change relabel f' _ (q, m) = relabel f' _ (q, m)
      rw [relabel_pushPerm, relabel_pushPerm, relabel_pushPerm_of_ne h]
    · rw [pushPerm_of_notMem f' _ _ hl, pushPerm_of_notMem f' _ _ hl, pushPerm_of_notMem f _ _ hn]

theorem pushPerm_eq_conj (hg : g ∈ localPermsOn D) (hk : RelabelsOn f D k) :
    pushPerm f g = k * g * k⁻¹ := by
  obtain ⟨σ, hσ, eq⟩ := hk
  rw [mul_assoc, ← inv_mul_eq_iff_eq_mul]
  refine Subtype.ext <| Equiv.ext fun ω => funext fun n => ?_
  change k.1.symm ((pushPerm f g).1 ω) n = g.1 (k.1.symm ω) n
  have agree : ∀ ω, ∀ n ∈ D, k.1.symm ω n = relabel f ω n := fun ω n hn =>
    (hσ ω n).trans (symbol_congr ω (eq n hn))
  by_cases hn : n ∈ D
  · rw [agree _ n hn, relabel_pushPerm]
    exact (congrFun (hg.2 (agree ω)) ⟨n, hn⟩).symm
  · rw [hg.1 _ n hn, hσ, hσ]
    refine (pushPerm_mem f hg).1 ω (n.1, σ n.1 n.2) fun h => ?_
    obtain ⟨m, hm, e⟩ := Finset.mem_map.1 h
    have e₁ : m.1 = n.1 := (congrArg Prod.fst e :)
    have e₂ : f m.2 = σ n.1 n.2 := congrArg Prod.snd e
    rw [← eq m hm, e₁] at e₂
    exact hn (Prod.ext e₁ ((σ _).injective e₂) ▸ hm)

theorem eventually_pushPerm_eq_conj (f g) : ∀ᶠ k in relabelFilter f, pushPerm f g = k * g * k⁻¹ :=
  let ⟨_, h⟩ := LocalPerm.exists_mem_localPermsOn g
  (eventually_relabelsOn f _).mono fun _ => pushPerm_eq_conj h

theorem pushPerm_congr (hg : g ∈ localPermsOn D) (h : ∀ n ∈ D, f n.2 = f' n.2) :
    pushPerm f g = pushPerm f' g := by
  obtain ⟨k, σ, hσ, eq⟩ := exists_relabelsOn f D
  rw [pushPerm_eq_conj hg ⟨σ, hσ, eq⟩,
    pushPerm_eq_conj hg ⟨σ, hσ, fun n hn => (eq n hn).trans (h n hn)⟩]

end FontaineMazurTheory
