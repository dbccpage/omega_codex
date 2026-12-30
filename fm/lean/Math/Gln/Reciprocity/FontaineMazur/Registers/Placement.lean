import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Profile.Copies

noncomputable section

open Function Discrete Filter

namespace FontaineMazurTheory

theorem isLocalPermOn_iff_piecewise {g : Equiv.Perm SampleSpace} {I : Finset Site} :
    IsLocalPermOn g I ↔ ∀ ω ω', g (I.piecewise ω ω') = I.piecewise (g ω) ω' := by
  refine ⟨fun h ω ω' => funext fun n => ?_, fun h => ⟨fun ω n hn => ?_, fun ω ω' e => ?_⟩⟩
  · by_cases hn : n ∈ I
    · rw [I.piecewise_eq_of_mem _ _ hn]
      exact congrFun (h.2 (x := I.piecewise ω ω') (y := ω) fun _ hi => I.piecewise_eq_of_mem _ _ hi) ⟨n, hn⟩
    · rw [h.1 _ n hn, I.piecewise_eq_of_notMem _ _ hn, I.piecewise_eq_of_notMem _ _ hn]
  · simpa [hn, Finset.piecewise_same] using congrFun (h ω ω) n
  · have : I.piecewise ω ω' = ω' := (I.piecewise_congr e fun _ _ => rfl).trans (I.piecewise_same ω')
    funext n
    simpa [this, pattern] using (congrFun (h ω ω') n).symm

@[ext] structure Placement (Ω : Type) where
  get : SampleSpace → Ω
  put : Ω → SampleSpace → SampleSpace
  get_put : ∀ a ω, get (put a ω) = a
  put_get : ∀ ω, put (get ω) ω = ω
  put_put : ∀ a b ω, put a (put b ω) = put a ω
  isLocal : ∀ᶠ I : Finset Site in atTop, (∀ ω ω', get (I.piecewise ω ω') = get ω) ∧
    ∀ a ω ω', put a (I.piecewise ω ω') = I.piecewise (put a ω) ω'

namespace Placement

attribute [simp] get_put put_get put_put

variable {Ω A A' B B' C : Type}

instance : MulAction LocalPerm (Placement Ω) where
  smul g P :=
    { get ω := P.get (g.1.symm ω)
      put a ω := g.1 (P.put a (g.1.symm ω))
      get_put := by simp
      put_get := by simp
      put_put := by simp
      isLocal := by
        filter_upwards [P.isLocal, LocalPerm.eventually_mem_localPermsOn g] with I h hg
        have h₁ := isLocalPermOn_iff_piecewise.1 hg
        have h₂ := (isLocalPermOn_iff_piecewise (g := g.1.symm)).1 (IsLocalPermOn.inv hg)
        simp [h₁, h₂, h.1, h.2] }
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem smul_get (g : LocalPerm) (P : Placement Ω) (ω) : (g • P).get ω = P.get (g.1.symm ω) := rfl

theorem get_smul (g : LocalPerm) (P : Placement Ω) : (g • P).get = g • P.get := rfl

@[simp] theorem smul_placement_apply (g : LocalPerm) (P : Placement Ω) (a ω) :
    (g • P).put a ω = g.1 (P.put a (g.1.symm ω)) := rfl

@[simps -fullyApplied] def map (P : Placement A) (e : A ≃ B) : Placement B where
  get ω := e (P.get ω)
  put b := P.put (e.symm b)
  get_put := by simp
  put_get := by simp
  put_put := by simp
  isLocal := P.isLocal.mono fun I h => by simp [h.1, h.2]

@[simps -fullyApplied] def fst (P : Placement (A × B)) : Placement A where
  get ω := (P.get ω).1
  put a ω := P.put (a, (P.get ω).2) ω
  get_put := by simp
  put_get := by simp
  put_put := by simp
  isLocal := P.isLocal.mono fun I h => by simp [h.1, h.2]

@[simps -fullyApplied] def snd (P : Placement (A × B)) : Placement B where
  get ω := (P.get ω).2
  put b ω := P.put ((P.get ω).1, b) ω
  get_put := by simp
  put_get := by simp
  put_put := by simp
  isLocal := P.isLocal.mono fun I h => by simp [h.1, h.2]

@[simp] theorem map_refl (P : Placement A) : P.map (.refl A) = P := rfl

@[simp] theorem map_map (P : Placement A) (e : A ≃ B) (e' : B ≃ C) :
    (P.map e).map e' = P.map (e.trans e') := rfl

theorem smul_map (g : LocalPerm) (P : Placement A) (e : A ≃ B) : g • P.map e = (g • P).map e := rfl

theorem smul_fst (g : LocalPerm) (P : Placement (A × B)) : g • P.fst = (g • P).fst := rfl

theorem smul_snd (g : LocalPerm) (P : Placement (A × B)) : g • P.snd = (g • P).snd := rfl

theorem fst_map_prodCongr (P : Placement (A × B)) (e : A ≃ A') (e' : B ≃ B') :
    (P.map (e.prodCongr e')).fst = P.fst.map e := by ext <;> simp

theorem snd_map_prodCongr (P : Placement (A × B)) (e : A ≃ A') (e' : B ≃ B') :
    (P.map (e.prodCongr e')).snd = P.snd.map e' := by ext <;> simp

def Apart (P : Placement A) (Q : Placement B) : Prop := ∀ a b ω, P.put a (Q.put b ω) = Q.put b (P.put a ω)

namespace Apart

variable {P : Placement A} {Q : Placement B} (h : Apart P Q)

include h

theorem symm : Apart Q P := fun a b ω => (h b a ω).symm

theorem get_put (b ω) : P.get (Q.put b ω) = P.get ω := by
  simpa using (congrArg P.get (h (P.get ω) b ω)).symm

@[simps -fullyApplied] def prod : Placement (A × B) where
  get ω := (P.get ω, Q.get ω)
  put a ω := P.put a.1 (Q.put a.2 ω)
  get_put := by simp [h.symm.get_put]
  put_get := by simp
  put_put a b ω := by simp [← h b.1]
  isLocal := by filter_upwards [P.isLocal, Q.isLocal] with I p q; simp [p.1, p.2, q.1, q.2]

@[simp] theorem prod_fst : h.prod.fst = P := by ext <;> simp

@[simp] theorem prod_snd : h.prod.snd = Q := by ext <;> simp [h _ _ _]

end Apart

def perm (P : Placement Ω) : Equiv.Perm Ω →* LocalPerm :=
  .mk' (fun σ => ⟨⟨fun ω => P.put (σ (P.get ω)) ω, fun ω => P.put (σ.symm (P.get ω)) ω,
      fun _ => by simp, fun _ => by simp⟩,
    P.isLocal.exists.imp fun I h => isLocalPermOn_iff_piecewise.2 fun ω ω' => by
      change P.put _ _ = I.piecewise (P.put _ _) _
      rw [h.1, h.2]⟩)
  fun σ τ => Subtype.ext <| Equiv.ext fun ω => by
    change P.put _ _ = P.put (σ (P.get (P.put _ _))) (P.put _ _)
    simp

@[simp] theorem perm_apply (P : Placement Ω) (σ ω) : (P.perm σ).1 ω = P.put (σ (P.get ω)) ω := rfl

@[simp] theorem perm_symm_apply (P : Placement Ω) (σ ω) :
    (P.perm σ).1.symm ω = P.put (σ.symm (P.get ω)) ω := rfl

theorem perm_smul (P : Placement Ω) (σ : Equiv.Perm Ω) : P.perm σ • P = P.map σ.symm := by ext <;> simp

theorem Apart.exists_smul_eq {P Q : Placement Ω} (h : Apart P Q) : ∃ g : LocalPerm, g • P = Q := by
  have : h.prod.perm (.prodComm Ω Ω) • h.prod.fst = h.prod.snd := by rw [smul_fst, perm_smul]; rfl
  exact ⟨_, by simpa using this⟩

@[simps -fullyApplied] def site (n : Site) : Placement (Discrete.Symbol n) where
  get ω := ω n
  put a ω := update ω n a
  get_put := by simp
  put_get := by simp
  put_put := by simp
  isLocal := (eventually_ge_atTop {n}).mono fun I h => by
    have hn : n ∈ I := h (Finset.mem_singleton_self n)
    simp [hn, Finset.update_piecewise_of_mem]

theorem apart_site {m n : Site} (h : m ≠ n) : Apart (site m) (site n) := fun _ _ _ => update_comm h.symm ..

theorem eventually_apart_site (P : Placement Ω) : ∀ᶠ n in cofinite, Apart P (site n) := by
  obtain ⟨I, -, h⟩ := P.isLocal.exists
  filter_upwards [I.eventually_cofinite_notMem] with n hn a b ω
  rw [← I.piecewise_same ω]
  simp only [site_put, h, I.update_piecewise_of_notMem _ _ hn]

theorem smul_site {f : ℕ ↪ ℕ} {k : LocalPerm} {q : ℕ+} {l : ℕ} (h : RelabelsOn f {(q, l)} k) :
    k • site (q, l) = site (q, f l) := by
  obtain ⟨σ, hσ, eq⟩ := h
  rw [← show σ q l = f l from eq (q, l) (by simp)]
  refine Placement.ext (funext fun ω => hσ ω _) (funext₂ fun a ω => ?_)
  refine k.1.eq_symm_apply.1 (funext fun n => ?_)
  change update (k.1.symm ω) (q, l) a n = k.1.symm (update ω (q, σ q l) a) n
  rw [hσ (update ω _ _)]
  by_cases hn : n = (q, l)
  · subst hn; simp
  · rw [update_of_ne hn, hσ, update_of_ne]
    rintro e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact hn (Prod.ext rfl ((σ _).injective e))

variable [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] [Finite B] [Nonempty B]

variable (Ω) in
def alphabet : ℕ+ := ⟨Nat.card Ω, Nat.card_pos⟩

variable (Ω) in
def code : ZMod (alphabet Ω) ≃ Ω := (Finite.card_eq.1 (Nat.card_zmod (alphabet Ω))).some

variable (Ω) in
def std (l : ℕ) : Placement Ω := (site (alphabet Ω, l)).map (code Ω)

variable (A B) in
theorem apart_std {l m : ℕ} (h : l ≠ m) : Apart (std A l) (std B m) := fun _ _ =>
  apart_site (m := (alphabet A, l)) (n := (alphabet B, m)) (by simp [h]) _ _

variable (Ω) in
theorem eventually_smul_std (f : ℕ ↪ ℕ) (l : ℕ) : ∀ᶠ k in relabelFilter f, k • std Ω l = std Ω (f l) :=
  (eventually_relabelsOn f _).mono fun _ h => congrArg (map · (code Ω)) (smul_site h)

variable (Ω) in
theorem eventually_apart_std (P : Placement C) : ∀ᶠ l in cofinite, Apart P (std Ω l) :=
  ((Prod.mk_right_injective (alphabet Ω)).tendsto_cofinite.eventually P.eventually_apart_site).mono
    fun _ h _ _ => h _ _

theorem exists_smul_eq (P Q : Placement Ω) : ∃ g : LocalPerm, g • P = Q := by
  obtain ⟨l, p, q⟩ := ((P.eventually_apart_std Ω).and (Q.eventually_apart_std Ω)).exists
  obtain ⟨g, hg⟩ := p.exists_smul_eq
  obtain ⟨k, hk⟩ := q.symm.exists_smul_eq
  exact ⟨k * g, by rw [mul_smul, hg, hk]⟩

def mover (P Q : Placement Ω) : LocalPerm := (exists_smul_eq P Q).choose

@[simp] theorem mover_smul (P Q : Placement Ω) : mover P Q • P = Q := (exists_smul_eq P Q).choose_spec

theorem bijective_code_pattern (l : ℕ) :
    Bijective fun w : Pattern {(alphabet Ω, l)} => code Ω (w ⟨(alphabet Ω, l), by simp⟩) :=
  (code Ω).bijective.comp (Equiv.piUnique fun n : ({(alphabet Ω, l)} : Finset Site) => Discrete.Symbol n).bijective

theorem uniform (P : Placement Ω) : Uniform P.get := by
  obtain ⟨g, rfl⟩ := exists_smul_eq (std Ω 0) P
  exact Uniform.smul (E := (std Ω 0).get) ⟨{(alphabet Ω, 0)}, _, ⟨Unit, fun _ => (),
    (Equiv.prodPUnit Ω).symm.bijective.comp (bijective_code_pattern 0)⟩, rfl⟩ g

def IsBlock (P : Placement C) (c : ℝ) (x : PartitionProfile) : Prop :=
  ∀ t ω ω', x t ω ω' ↔ (t ≤ c → P.get ω = P.get ω') ∧ (t ≤ 0 → P.put (P.get ω') ω = ω')

variable {c : ℝ} {x : PartitionProfile}

theorem IsBlock.smul {P : Placement C} (h : P.IsBlock c x) (g : LocalPerm) : (g • P).IsBlock c (g • x) :=
  fun t ω ω' => (h t (g.1.symm ω) (g.1.symm ω')).trans (by simp [Equiv.eq_symm_apply])

theorem IsBlock.map {P : Placement C} (h : P.IsBlock c x) (e : C ≃ A') : (P.map e).IsBlock c x :=
  fun t ω ω' => (h t ω ω').trans (by simp)

theorem isBlock_of_sites {P : Placement C} {I : Finset Site}
    (h : ∀ ω ω', P.put (P.get ω') ω = I.piecewise ω' ω) : P.IsBlock c (.block c I) := fun t ω ω' => by
  have : P.get ω = P.get ω' ↔ P.put (P.get ω') ω = ω :=
    ⟨fun e => by simp [← e], fun e => by simpa using (congrArg P.get e).symm⟩
  rw [this, h, PartitionProfile.ofCoeffs_iff]
  simp only [funext_iff, Finset.piecewise, Finsupp.indicator_apply]
  grind

theorem isBlock_site (n : Site) : (site n).IsBlock c (.block c {n}) :=
  isBlock_of_sites fun _ _ => by simp [Finset.piecewise_singleton]

def block (P : Placement Ω) (c : ℝ) : PartitionProfile := mover (std Ω 0) P • .block c {(alphabet Ω, 0)}

theorem isBlock_block (P : Placement Ω) (c : ℝ) : P.IsBlock c (P.block c) := by
  have : (mover (std Ω 0) P • std Ω 0).IsBlock c (P.block c) := ((isBlock_site _).map _).smul _
  rwa [mover_smul] at this

theorem IsBlock.eq {P : Placement Ω} (h : P.IsBlock c x) : P.block c = x := by
  ext t ω ω'
  exact (P.isBlock_block c t ω ω').trans (h t ω ω').symm

theorem block_smul (g : LocalPerm) (P : Placement Ω) (c : ℝ) : (g • P).block c = g • P.block c :=
  ((P.isBlock_block c).smul g).eq

@[simp] theorem block_map (P : Placement A) (e : A ≃ B) (c : ℝ) : (P.map e).block c = P.block c :=
  ((P.isBlock_block c).map e).eq

theorem block_site (n : Site) (c : ℝ) : (site n).block c = .block c {n} := (isBlock_site n).eq

theorem block_std (l : ℕ) (c : ℝ) : (std Ω l).block c = .block c {(alphabet Ω, l)} :=
  ((isBlock_site _).map _).eq

theorem block_prod_std {l m : ℕ} (h : l ≠ m) (c : ℝ) :
    (apart_std A B h).prod.block c = .block c {(alphabet A, l), (alphabet B, m)} :=
  IsBlock.eq <| isBlock_of_sites fun _ _ => by
    simp only [Apart.prod_put, Apart.prod_get]
    simp [std, Finset.piecewise_insert, Finset.piecewise_singleton]

end Placement

end FontaineMazurTheory
