import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.HammingFactors
import Gln.GaussianModel.RankTwo.Multipliers.Jets.MovingSubspacesLeak
import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.KernelPerturbation

namespace RankTwoForms.Binomial
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset SubsystemClass

variable {K L : Ground} {M : Lin} [Tensor M] [Complete M] [IsRich M] {g : ℕ → Perm Site} {S T V : Set Site} {Y D C N A R : (Fun K.k).Sub Unit} {Λ θ : ℝ} {m q r s : ℕ}

structure Sections (g : ℕ → Perm Site) (S T V : Set Site) (m : ℕ) (Y D C N A R : (Fun K.k).Sub Unit) (Λ θ : ℝ) : Prop extends
    Factors (g · '' T) S V (range m) (fun i => perm (g i) Y) N A R Λ where
  copies : Copies ∅ T g
  sites : On T Y ∧ On T D ∧ On T C
  new (i) : On Vᶜ (perm (g i) D)
  on_rel : On V R
  field : K.S.V.field D
  const : K.S.V.const C
  nonneg : 0 ≤ θ
  pos : 0 < exc ⊤ D * exc ⊤ Y
  near : exc C (D ⊔ Y) ≤ θ * (exc ⊤ D * exc ⊤ Y)

namespace Sections
variable (h : Sections g S T V m Y D C N A R Λ θ)
include h

theorem rank_sup : exc ⊤ (D ⊔ Y) = exc ⊤ D * exc ⊤ Y := by
  simpa [← Hom.map_sup, excess_eq_rank_sub_rank_inf₂, mul_comm, sup_comm] using excess_inf_sup_of_on_compl₂ (Class.top _) (h.on_factor 0) (Class.top _) (h.new 0)

theorem rank_eq : exc N ((range m).sup (fun i => perm (g i) Y) ⊔ A) = exc ⊤ Y ^ m * exc N A := by
  rw [h.rank, ← Sys.rank_sys ⊤, sys_copies h.copies h.sites.1]; simp

theorem map (f : K.Hom L) : letI σ := Fun.map f.emb; Sections g S T V m (σ Y) (σ D) (σ C) (σ N) (σ A) (σ R) Λ θ :=
  have top (Z : (Fun K.k).Sub Unit) : exc ⊤ (Fun.map f.emb Z) = exc ⊤ Z := by simp [excess_eq_rank_sub_rank_inf₂]
  ⟨by simpa using h.toFactors.map f, h.copies, by simpa using h.sites, fun i => by simpa using (Fun.map f.emb).on (h.new i), SitedFieldEmbedding.on _ h.on_rel, field_map f h.field,
    by obtain ⟨⟨_, c, _⟩, rfl⟩ := f.change; exact c h.const, h.nonneg, by simpa only [top] using h.pos, by simpa only [top, ← Hom.map_sup, Emb.excess_hom_eq] using h.near⟩

theorem exc_value_le_exp_mul (ψ : Spot K.S.V.const K.S.V.field M) (o : ∀ i, Disjoint ψ.sites (g i '' T)) (v : Disjoint ψ.sites V) (l : r + s ≤ q + 1) (b : (θ + θ) * m ≤ s) :
    exc (ψ.base (atLeast (range m) (fun i => perm (g i) C) q ⊓ N))
      (atLeast (range m) (fun i => ψ (perm (g i) Y)) r ⊓ ψ.base N ⊔ ψ.base R ⊔ ψ ((range m).sup fun i => perm (g i) D)) ≤
      Real.exp (-2 * θ ^ 2 * m) * (exc ⊤ D ^ m * (Λ * (exc ⊤ Y ^ m * exc N A))) := by
  have k (i) := K.S.V.const.perm_mem (g i) h.const
  have c (i) := And.intro (K.S.V.le (k i)) (On.image h.sites.2.2 (g i))
  have d (i) := And.intro (K.S.V.field.perm_mem (g i) h.field) (On.image h.sites.2.1 (g i))
  have e (i) : K.S.V.field (perm (g i) D ⊔ perm (g i) Y) ∧ On (g i '' T) (perm (g i) D ⊔ perm (g i) Y) := Class.sup (_ ⊓ On _) (d i) (h.factor i)
  have words (r) : ψ.base (atLeast (range m) (fun i => perm (g i) C) r) = atLeast (range m) (fun i => ψ (perm (g i) C)) r :=
    (emb_atLeast _ k ..).trans (atLeast_congr (fun i _ => (ψ.const (k i) (On.compl (c i).2 (o i))).symm) _)
  have small := hoeffding_exc_atLeast_le h.copies h.sites.2.2 (Class.sup _ h.sites.2.1 h.sites.1) (h.rank_sup ▸ h.pos) (h.rank_sup ▸ h.near) h.nonneg b
  simp only [Hom.map_sup] at small
  have oc := Class.atLeast (s := range m) (k := s) (On ψ.sitesᶜ) fun i _ => On.compl (c i).2 (o i)
  replace small := (ψ.spec.exc_value_le₂ ⟨Class.atLeast _ fun i _ => (c i).1, oc⟩ (Class.finsetSup _ fun i _ => ⟨(e i).1, On.compl (e i).2 (o i)⟩)).trans small
  rw [ψ.const (Class.atLeast _ fun i _ => k i) oc, words, (value_inf_sup ψ h.pairwise o e _).2] at small
  refine le_trans ?_ ((h.exc_base_sup_le_mul_exc ψ o v c e d h.new (fun _ => rfl) l (.inl small)).trans_eq (by rw [h.rank_sup]; ring))
  rw [ψ.base.map_inf (Class.atLeast _ fun i _ => k i) h.isMinimiser.source, words, (value_inf_sup ψ h.pairwise o d _).2]
  have ind {Z : (Fun K.k).Sub Unit} {i} (z : K.S.V.field Z ∧ On (g i '' T) Z) : Indep (ψ Z) (ψ.base N) :=
    On.indep (ψ.on z.1 (On.compl z.2 (o i)) z.2) (ψ.base.on h.isMinimiser.source h.on_source) (Set.disjoint_union_left.2 ⟨(h.apart i).symm, v.mono_right h.subset⟩)
  have := inf_le_inf_right (ψ.base N) (atLeast_value_le ψ h.pairwise o d h.factor h.new h.on_factor (range m) r)
  rw [(Indep.finsetSup fun i _ => ind (d i)).sup_inf (Indep.atLeast fun i _ => ind (h.factor i))] at this
  exact excess_mono₃ le_rfl (by order)

theorem exc_sections_le_exp_mul (l : r + s ≤ q + 1) (b : (θ + θ) * m ≤ s) :
    exc (atLeast (range m) (fun i => perm (g i) C) q ⊓ N) (atLeast (range m) (fun i => perm (g i) Y) r ⊓ N ⊔ R ⊔ (range m).sup fun i => perm (g i) D) ≤
      Real.exp (-2 * θ ^ 2 * m) * (exc ⊤ D ^ m * (Λ * (exc ⊤ Y ^ m * exc N A))) := h.exc_value_le_exp_mul (.moving K.S.V.le) (by simp) (by simp) l b

theorem exc_words_le_exp_mul {Z : (Fun K.k).Sub Unit} (f : K.S.V.field Z) (o : On T Z) (le : Y ≤ C ⊔ D ⊔ Z) (small : rk Z ≤ θ * (exc ⊤ D * exc ⊤ Y)) (l : r + s ≤ q + 1) (b : (θ + θ) * m ≤ s) :
    exc (atLeast (range m) (fun i => perm (g i) Y) q ⊓ N) (atLeast (range m) (fun i => perm (g i) C) r ⊓ N ⊔ ((range m).sup (fun i => perm (g i) D) ⊔ R)) ≤
      Real.exp (-2 * θ ^ 2 * m) * (exc ⊤ D ^ m * (Λ * (exc ⊤ Y ^ m * exc N A))) := by
  obtain ⟨y, d, c⟩ := h.sites
  have ind {Z : (Fun K.k).Sub Unit} (z : On T Z) (r) : Indep (atLeast (range m) (fun i => perm (g i) Z) r) N :=
    .atLeast fun i _ => (On.indep h.on_source (On.image z _) (h.apart i)).symm
  have split {Z Z' : (Fun K.k).Sub Unit} (z : On T Z) (z' : On T Z') {r s q} (l : r + s ≤ q + 1) := inf_le_inf_right N
    (atLeast_sup_le h.pairwise (fun i => On.image z (g i)) (fun i => On.image z' (g i)) l (range m)) |>.trans_eq ((ind z r).sup_inf (ind z' s))
  have a₁ := inf_le_inf_right N (atLeast_mono (s := range m) subset_rfl (fun i _ => (perm (g i)).mono le) q)
  have a₂ := split (Class.sup _ c d) o l
  have a₃ := split c d (le_refl (r + 1))
  simp only [Hom.map_sup, atLeast_one] at a₁ a₂ a₃
  refine (excess_triangle₄ _ (_ ⊔ atLeast (range m) (fun i => perm (g i) Z) s ⊓ N) _).trans <|
    (add_le_add (excess_eq_zero₂.2 (a₁.trans (a₂.trans (sup_le_sup_right a₃ _)))).le (excess_sup_le₂ ..)).trans ?_
  rw [excess_eq_zero₂.2 (by order), zero_add, zero_add]
  refine (excess_mono₃ le_rfl le_sup_right).trans ?_
  let z := K.centre
  have fz := Class.atLeast (s := range m) (k := s) K.S.V.field.toClass fun i _ => K.S.V.field.perm_mem (g i) f
  have fd := Class.finsetSup (s := range m) K.S.V.field.toClass fun i _ => K.S.V.field.perm_mem (g i) h.field
  have n := K.S.V.le h.isMinimiser.source
  have ρ := K.S.V.le h.isMinimiser.mem
  have first := h.excess_le_centre z (z.value.on fz (Class.atLeast _ fun i _ => On.compl (On.image o _) (h.apart i))) (z.value.on fd (Class.finsetSup _ fun i _ => h.new i))
  rw [← z.value.map_inf fz n, ← z.value.map_sup fd ρ, z.value.exc_apply_apply (Class.inf _ fz n) (Class.sup _ fd ρ)] at first
  have rank : exc ⊤ (Fun.const _ (z.value D) ⊔ Fun.map z.emb Y) = exc ⊤ D * exc ⊤ Y := by
    have := excess_inf_sup_of_on_compl₂ (Class.top _) ((Fun.map z.emb).on (on_perm.1 (h.on_factor 0))) (Class.top _) ((Fun.const _).on (z.value.on h.field (on_perm.1 (h.new 0))))
    simpa [excess_eq_rank_sub_rank_inf₂, mul_comm, sup_comm, h.field] using this
  have second := hoeffding_exc_atLeast_le h.copies ((Fun.const _).on (z.value.on f o)) (Class.sup _ ((Fun.const _).on (z.value.on h.field d)) ((Fun.map z.emb).on y))
    (rank ▸ h.pos) ((excess_le_rk₂ ..).trans (by simpa [rank, f] using small)) h.nonneg b
  rw [emb_atLeast _ (by simpa), z.value.map_finsetSup (by simp [h.field])] at first
  simp only [Hom.map_atLeast, Hom.map_finsetSup, z.value.map_perm _ f, z.value.map_perm _ h.field, SitedFieldEmbedding.map_perm, ← sup_sup] at first
  simp only [Hom.map_sup, rank] at second
  exact first.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right second (exc_nonneg N A)) h.isMinimiser.nonneg).trans_eq (by ring))

theorem excess_sections_near_centre_le {r' s'} (z : Centre K L) (ψ : Spot L.S.V.const L.S.V.field M) (o : ∀ i, Disjoint ψ.sites (g i '' T)) (v : Disjoint ψ.sites V) (l : r + s ≤ q + 1)
    (l' : r' + s' ≤ r + 1) (b : (θ + θ) * m ≤ s) :
    exc (ψ.base (Fun.map z.emb (atLeast (range m) (fun i => perm (g i) C) q ⊓ N)))
      (ψ.base (Fun.const _ (z.value (atLeast (range m) (fun i => perm (g i) Y) r' ⊓ N ⊔ R))) ⊔ ψ (Fun.map z.emb ((range m).sup fun i => perm (g i) D))) ≤
      (Real.exp (-2 * θ ^ 2 * m) + ψ.share (subsystemClassMk (Fun.const _ (z.value (atLeast (range m) (fun i => perm (g i) Y) s'))) ⊤ (Fun.map z.emb ((range m).sup fun i => perm (g i) Y)))) *
        (exc ⊤ D ^ m * (Λ * (exc ⊤ Y ^ m * exc N A))) := by
  have k := h.map z.toHom
  have top (Z : (Fun K.k).Sub Unit) : exc ⊤ (Fun.map z.emb Z) = exc ⊤ Z := by simp [excess_eq_rank_sub_rank_inf₂]
  have power {Z : (Fun K.k).Sub Unit} (z : On T Z) : exc ⊤ ((range m).sup fun i => perm (g i) Z) = exc ⊤ Z ^ m := by simpa using congrArg Sys.rank (sys_copies h.copies z m)
  have first := k.exc_value_le_exp_mul ψ o v l b
  simp only [← SitedFieldEmbedding.map_perm, ← Hom.map_atLeast, ← Hom.map_finsetSup, ← Hom.map_inf, top, Emb.excess_hom_eq] at first
  have second := (h.triangle z ψ o v l' (power h.sites.1 ▸ pow_pos (pos_of_mul_pos_right h.pos (exc_nonneg ..)) m)).2
  have keeps {Z : (Fun L.k).Sub Unit} (c : L.S.V.const Z) (z : On V Z) : ψ.Keeps V (ψ.base Z) := Spot.keeps_of_off (ψ.base.on c z) (ψ.base.on c (On.compl z v))
  have mem : (K.S.V.field.toClass ⊓ On V) (atLeast (range m) (fun i => perm (g i) Y) r' ⊓ N ⊔ R) := Class.sup _ (Class.inf _
    (Class.atLeast _ fun i _ => ⟨(h.factor i).1, h.on_factor i⟩) ⟨K.S.V.le h.isMinimiser.source, On.mono h.on_source h.subset⟩) ⟨K.S.V.le h.isMinimiser.mem, h.on_rel⟩
  rw [add_mul]
  refine (excess_triangle₄ ..).trans (add_le_add first ?_)
  refine (excess_sup_le₂ ..).trans ?_
  rw [excess_eq_zero₂.2 le_sup_right, add_zero, Spot.Keeps.excess_sup_value_eq_mul_corank (.sup (.inf (.atLeast (fun i _ => Spot.keeps_value (field_map z.toHom (h.factor i).1) (SitedFieldEmbedding.on _ (On.compl (h.on_factor i) v)) (SitedFieldEmbedding.on _ (h.on_factor i))) _)
    (keeps k.isMinimiser.source (On.mono k.on_source h.subset))) (keeps k.isMinimiser.mem k.on_rel)) (keeps (const_mem L _) (SitedFieldEmbedding.on _ (z.value.on mem.1 mem.2)))
    (field_map _ (Class.finsetSup _ (by simp [h.field]))) (SitedFieldEmbedding.on _ (Class.finsetSup _ fun i _ => Set.compl_union .. ▸ On.inter (h.new i) (On.compl (On.image h.sites.2.1 _) (o i)))),
    show ∀ Z : (Fun L.k).Sub Unit, 1 - rk Z = exc ⊤ Z by simp [excess_eq_rank_sub_rank_inf₂], top, power h.sites.2.1]
  exact (mul_le_mul_of_nonneg_right second (pow_nonneg (exc_nonneg ..) _)).trans_eq (by rw [h.rank_eq]; ring)

end Sections

theorem leak_share_freeze_complement_le {O : Origin K} {B : Ball} {G Z : (Fun K.k).Sub Unit} {c : ℝ} (v : V.Countable) (kg : K.S.V.const G) (kc : K.S.V.const C) (fz : K.S.V.field Z) (fd : K.S.V.field D)
    (e : G ⊓ Z = ⊥) (i : Indep G D) (j : Indep Z D)
    (z : Centre K L) (h : ∀ {M : Lin} [Tensor M] [Complete M] [IsRich M] (ψ : Spot L.S.V.const L.S.V.field M), Disjoint ψ.sites V →
      (∀ X : SubsystemClass _, X.Over L.S.V.const L.S.V.field → ψ.share X = (O.spot z B m).share X) →
      exc (ψ.base (Fun.map z.emb C)) (ψ.base (Fun.const _ (z.value Z)) ⊔ ψ (Fun.map z.emb D)) ≤ c) :
    exc G D * (O.spot z B m).share (z.freeze (subsystemClassMk (G ⊓ (C ⊔ Z)) G D)) ≤ c := by
  obtain ⟨U, u, og, oc, oz, od⟩ := Site.exists_large ((eventually_on G).and ((eventually_on C).and ((eventually_on Z).and (eventually_on D))))
  obtain ⟨ψ, off, -, same⟩ := (O.spot z B m).exists_copy (v.union u)
  rw [Set.disjoint_union_right] at off
  refine le_trans ?_ (h ψ off.1 same)
  obtain p | p := (exc_nonneg G D).eq_or_lt
  · simp [← p]
  have f : K.S.V.field (G ⊓ (C ⊔ Z)) := Class.inf _ (K.S.V.le kg) (Class.sup _ (K.S.V.le kc) fz)
  have cg : L.S.V.const (Fun.map z.emb G) := z.const_value kg ▸ const_mem L _
  have ov : (subsystemClassMk (Fun.const _ (z.value (G ⊓ (C ⊔ Z)))) (Fun.map z.emb G) (Fun.map z.emb D)).Over L.S.V.const L.S.V.field := over_subsystemClassMk.2 ⟨const_mem L _,
    z.const_value kg ▸ (Fun.const _).mono (z.value.mono f (K.S.V.le kg) inf_le_left), cg, field_map _ fd, by simpa using p⟩
  have og' := (Fun.map z.emb).on (On.compl og off.2)
  have od' := (Fun.map z.emb).on (On.compl od off.2)
  obtain ⟨W, a, b⟩ := Indep.exists_common (X := ![G, Z]) (Y := fun _ : Unit => D) (by simp [Fin.forall_fin_two, i, j])
  rw [z.freeze_subsystemClassMk f, ← same _ ov, ψ.share_subsys ov (SitedFieldEmbedding.on _ (z.value.on f (On.compl (Class.inf _ og (Class.sup _ oc oz)) off.2))) og' od', Emb.excess_hom_eq,
    mul_div_cancel₀ _ p.ne', ψ.map_inf_of_indep (L.S.V.le cg) (field_map _ fd) og' od' (On.indep_compl (SitedFieldEmbedding.on _ (a 0)) (SitedFieldEmbedding.on _ (b ()))), ψ.const cg og',
    ← z.const_value kg, ← z.const_value kc, z.value.map_inf (K.S.V.le kg) (Class.sup _ (K.S.V.le kc) fz), z.value.map_sup (K.S.V.le kc) fz]
  let σ := ψ.base.after (Fun.const L.k) fun _ _ => const_mem L
  have on {X : (Fun K.k).Sub Unit} (f : K.S.V.field X) (w : On W X) (u : On U X) : On (W ∩ U) (σ (z.value X)) := σ.on (z.value.on f (On.inter w u))
  have ker := kernel_inf_sup (on (K.S.V.le kg) (a 0) og) (on fz (a 1) oz) (Class.top _)
    (On.mono (ψ.on (field_map z.toHom fd) od' (SitedFieldEmbedding.on _ (b ()))) (by have := off.2; grind))
  rw [inf_top_eq, ← Hom.map_inf, ← z.value.map_inf (K.S.V.le kg) fz, e] at ker
  change exc (σ (z.value G ⊓ (z.value C ⊔ z.value Z))) (σ (z.value G) ⊓ _) ≤ exc (σ (z.value C)) (σ (z.value Z) ⊔ _)
  simp at ker
  rw [← ker, Hom.map_inf, Hom.map_sup, Hulls.excess_inf_right_of_le₂ inf_le_left]
  exact (excess_mono₃ inf_le_right le_rfl).trans ((excess_sup_le₂ ..).trans (by rw [excess_eq_zero₂.2 (le_sup_left (a := σ (z.value Z))), add_zero]))

end RankTwoForms.Binomial
