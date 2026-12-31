import Gln.Reciprocity.FontaineMazur.Zeros.Koszul.Sections
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.ConstantSubspaces

noncomputable section

open MetricLattice Finset

namespace FontaineMazurTheory.Zeros.Koszul

variable {κ : Type} {s t : Finset κ} {x : κ → ℚ}

def supp (s : Finset κ) : Submodule ℚ (κ → ℚ) where
  carrier := {x | ∀ σ ∉ s, x σ = 0}
  add_mem' h h' σ out := by simp [h σ out, h' σ out]
  zero_mem' _ _ := rfl
  smul_mem' _ _ h σ out := by simp [h σ out]

theorem mem_supp : x ∈ supp s ↔ ∀ σ, x σ ≠ 0 → σ ∈ s := forall_congr' fun _ => not_imp_comm

theorem supp_mono (h : s ⊆ t) : supp s ≤ supp t := fun _ hx σ out => hx σ (mt (@h σ) out)

@[simp] theorem supp_empty : supp (∅ : Finset κ) = ⊥ := by ext; simp [mem_supp, funext_iff]

theorem eq_zero_of_mem_supp (h : Disjoint s t) (hs : x ∈ supp s) (ht : x ∈ supp t) : x = 0 :=
  funext fun σ => by_contra fun ne => disjoint_left.1 h (mem_supp.1 hs σ ne) (mem_supp.1 ht σ ne)

theorem supp_inf_supp (h : Disjoint s t) : supp s ⊓ supp t = ⊥ :=
  eq_bot_iff.2 fun _ hx => eq_zero_of_mem_supp h hx.1 hx.2

variable [DecidableEq κ]

theorem supp_union (s t : Finset κ) : supp (s ∪ t) = supp s ⊔ supp t := by
  refine le_antisymm (fun x hx => Submodule.mem_sup.2 ?_) (sup_le (supp_mono subset_union_left) (supp_mono subset_union_right))
  refine ⟨fun σ => if σ ∈ s then x σ else 0, fun _ h => if_neg h, fun σ => if σ ∈ s then 0 else x σ, fun σ h => ?_, ?_⟩
  · have := hx σ; grind
  · ext σ; simp only [Pi.add_apply]; grind

theorem supp_singleton (σ : κ) : supp {σ} = ℚ ∙ Pi.single σ 1 := by
  refine le_antisymm (fun x hx => Submodule.mem_span_singleton.2 ⟨x σ, funext fun τ => ?_⟩)
    ((Submodule.span_singleton_le_iff_mem ..).2 fun τ h => Pi.single_eq_of_ne (by simpa using h) _)
  by_cases h : τ = σ
  · simp [h]
  · simp [h, hx τ (by simpa using h)]

variable {Λ : DepthSpace} {G : Ground Λ} {ι : Type} [Countable ι] {o : ι}

variable (G o κ) in
structure Coords where
  sub : BoundedLatticeHom (Submodule ℚ (κ → ℚ)) G.Sub
  on_sub : ∀ K, G.IsSupportedOnFactors {o} (sub K)
  degGE : ∀ K, (sub K).DegGE 0
  unit : ℝ
  unit_pos : 0 < unit
  val_line : ∀ σ, val (sub (supp {σ})) = unit

structure Off (o : ι) (V : κ → G.Sub) : Prop where
  away : ∀ σ, G.IsSupportedOnFactors {o}ᶜ (V σ)
  finDeg : ∀ σ, (V σ).FinDeg

variable {V V' V'' : κ → G.Sub} {K K' : Submodule ℚ (κ → ℚ)} {e : ℝ}

omit [DecidableEq κ] in
theorem Off.inf (h : Off o V) (h' : Off o V') : Off o fun σ => V σ ⊓ V' σ :=
  ⟨fun σ => (h.1 σ).inf (h'.1 σ), fun σ => (h.2 σ).inf (h'.2 σ)⟩

omit [DecidableEq κ] in
theorem Off.comp (h : Off o V) (f : κ → κ) : Off o fun σ => V (f σ) := ⟨fun _ => h.1 _, fun _ => h.2 _⟩

def Carries (f : (κ → ℚ) →ₗ[ℚ] κ → ℚ) (s t : Finset κ) (V V' : κ → G.Sub) : Prop :=
  ∀ x ∈ supp s, ∀ τ, f x τ ≠ 0 → τ ∈ t ∧ ∃ σ, x σ ≠ 0 ∧ V σ ≤ V' τ

omit [DecidableEq κ] in
theorem Carries.mem {f} (h : Carries f s t V V') (hx : x ∈ supp s) : f x ∈ supp t := mem_supp.2 fun τ ne => (h x hx τ ne).1

variable [Fintype κ]

variable (G o κ) in
theorem nonempty_coords [Nonempty κ] : Nonempty (Coords κ G o) := by
  obtain ⟨c⟩ := G.nonempty_constants (κ → ℚ)
  refine ⟨(G.copy o).sub.comp c.sub, fun _ => G.on_copy_self _, fun K => (G.copy o).degGE_sub (c.degGE K),
    1 / Fintype.card κ, by positivity, fun σ => ?_⟩
  rw [BoundedLatticeHom.comp_apply, Embedding.val_sub, c.val_sub, supp_singleton, finrank_span_singleton (by simp)]
  simp

namespace Coords

variable (c : Coords κ G o)

def total (V : κ → G.Sub) : G.Sub := univ.inf fun σ => V σ ⊔ c.sub (supp {σ}ᶜ)

def count (e : ℝ) (V : κ → G.Sub) (K : Submodule ℚ (κ → ℚ)) : ℝ := sections ⊥ (c.total V ⊓ c.sub K) e / c.unit

omit [DecidableEq κ] [Fintype κ] in
@[gcongr] theorem sub_mono (h : K ≤ K') : c.sub K ≤ c.sub K' := OrderHomClass.mono _ h

omit [DecidableEq κ] [Fintype κ] in
theorem inf_sub_sup {S : G.Sub} (h : G.IsSupportedOnFactors {o}ᶜ S) (K K') : S ⊓ c.sub (K ⊔ K') = S ⊓ c.sub K ⊔ S ⊓ c.sub K' := by
  rw [map_sup]
  exact (h.distributes (by simpa using c.on_sub K) (by simpa using c.on_sub K')).inf_sup

theorem finDeg (h : Off o V) (K) : (c.total V ⊓ c.sub K).FinDeg :=
  (inf_induction .top (fun _ a _ b => a.inf b) fun σ _ => (h.2 σ).sup (c.degGE _).1 : (c.total V).FinDeg).inf (c.degGE K).1

theorem neutral (h : ∀ σ, (V σ).DegGE 0) (K) : (c.total V ⊓ c.sub K).DegGE 0 :=
  neutral_inf (inf_induction (p := fun S : G.Sub => S.DegGE 0) ⟨.top, by simp⟩ (fun _ a _ b => neutral_inf a b)
    fun σ _ => neutral_sup (h σ) (c.degGE _)) (c.degGE K)

theorem inf_le_total {S : G.Sub} (h : ∀ σ ∈ s, S ≤ V σ) : S ⊓ c.sub (supp s) ≤ c.total V := Finset.le_inf fun σ _ => by
  by_cases mem : σ ∈ s
  · exact inf_le_left.trans ((h σ mem).trans le_sup_left)
  · exact inf_le_right.trans ((c.sub_mono (supp_mono (by simpa using mem))).trans le_sup_right)

theorem total_inf (h : Off o V) (h' : Off o V') : (c.total fun σ => V σ ⊓ V' σ) = c.total V ⊓ c.total V' := by
  rw [total, total, total, ← Finset.inf_inf]
  refine inf_congr rfl fun σ _ => ?_
  simpa only [sup_comm, Pi.inf_apply] using ((c.on_sub _).distributes (h.1 σ) (h'.1 σ)).sup_inf

theorem total_inf_supp (h : Off o V) (s : Finset κ) :
    c.total V ⊓ c.sub (supp s) = s.sup fun σ => V σ ⊓ c.sub (supp {σ}) := by
  induction s using Finset.induction with
  | empty => simp
  | insert σ s out ih =>
    have line : V σ ⊓ c.sub (supp {σ}) ≤ c.total V ⊓ c.sub (supp (insert σ s)) :=
      le_inf (c.inf_le_total (by simp)) (inf_le_right.trans (c.sub_mono (supp_mono (by simp))))
    have top : supp {σ} ⊔ supp {σ}ᶜ = ⊤ := by rw [← supp_union, union_compl]; ext; simp [mem_supp]
    have h₁ := c.inf_sub_sup (h.1 σ) (supp {σ}) (supp {σ}ᶜ)
    rw [top, map_top, inf_top_eq] at h₁
    have h₂ : c.total V ≤ V σ ⊓ c.sub (supp {σ}) ⊔ c.sub (supp {σ}ᶜ) :=
      (Finset.inf_le (mem_univ σ)).trans (sup_le (h₁.trans_le (sup_le_sup_left inf_le_right _)) le_sup_right)
    have h₃ : supp {σ}ᶜ ⊓ supp (insert σ s) = supp s := by
      ext; simp only [Submodule.mem_inf, mem_supp, mem_compl]; grind
    rw [sup_insert, ← ih, ← h₃, map_inf, inf_left_comm, ← sup_inf_assoc_of_le _ line]
    exact (inf_eq_right.2 (inf_le_left.trans h₂)).symm

theorem total_le (h : Off o V) {S : G.Sub} (le : ∀ σ ∈ s, V σ ≤ S) : c.total V ⊓ c.sub (supp s) ≤ S :=
  (c.total_inf_supp h s).trans_le (Finset.sup_le fun σ mem => inf_le_left.trans (le σ mem))

theorem total_congr (hK : K ≤ supp s) (eq : ∀ σ ∈ s, V σ = V' σ) : c.total V ⊓ c.sub K = c.total V' ⊓ c.sub K := by
  suffices ∀ {V V' : κ → G.Sub}, (∀ σ ∈ s, V σ = V' σ) → c.total V ⊓ c.sub K ≤ c.total V' ⊓ c.sub K from
    le_antisymm (this eq) (this fun σ h => (eq σ h).symm)
  refine fun {V V'} eq => le_inf (Finset.le_inf fun σ _ => ?_) inf_le_right
  by_cases mem : σ ∈ s
  · rw [← eq σ mem]; exact inf_le_left.trans (Finset.inf_le (mem_univ σ))
  · exact inf_le_right.trans ((c.sub_mono (hK.trans (supp_mono (by simpa using mem)))).trans le_sup_right)

theorem count_congr (hK : K ≤ supp s) (eq : ∀ σ ∈ s, V σ = V' σ) : c.count e V K = c.count e V' K := by
  rw [count, count, c.total_congr hK eq]

theorem count_mono (h : Off o V) (le : K ≤ K') : c.count e V K ≤ c.count e V K' :=
  div_le_div_of_nonneg_right (sections_mono (c.finDeg h K) (by gcongr)) c.unit_pos.le

@[simp] theorem count_bot : c.count e V ⊥ = 0 := by simp [count]

theorem add_le_count (h : Off o V) (apart : K ⊓ K' = ⊥) : c.count e V K + c.count e V K' ≤ c.count e V (K ⊔ K') := by
  have := sections_supermodular (e := e) (c.finDeg h K) (c.finDeg h K')
  rw [← inf_inf_distrib_left, ← map_inf, apart, map_bot, inf_bot_eq, sections_bot, add_zero] at this
  rw [count, count, ← add_div]
  refine div_le_div_of_nonneg_right (this.trans (sections_mono ((c.finDeg h K).sup (c.finDeg h K')) ?_)) c.unit_pos.le
  rw [map_sup]; exact le_inf_sup

theorem count_le_of_le_sup (h : Off o V) (h' : Off o V') {Γ} (apart : Γ ⊓ K' = ⊥)
    (le : c.total V ⊓ c.sub K ≤ c.total V' ⊓ c.sub K' ⊔ c.sub Γ) : c.count e V K ≤ c.count e V (K ⊓ Γ) + c.count e V' K' := by
  rw [count, count, count, ← add_div, map_inf, ← inf_assoc]
  exact div_le_div_of_nonneg_right (sections_le_of_le_sup (c.finDeg h K) (c.finDeg h' K') (c.degGE Γ) (c.degGE K')
    (by rw [← map_inf, apart, map_bot]) inf_le_right le) c.unit_pos.le

theorem count_le_add (h : Off o V) (apart : Disjoint s t) (le : K ≤ supp (s ∪ t)) :
    c.count e V K ≤ c.count e V (K ⊓ supp s) + c.count e V (supp t) := by
  refine c.count_le_of_le_sup h h (supp_inf_supp apart) ((inf_le_inf_left _ (c.sub_mono le)).trans ?_)
  rw [c.total_inf_supp h, sup_union, ← c.total_inf_supp h, ← c.total_inf_supp h]
  order

theorem count_supp (h : Off o V) (s : Finset κ) : c.count e V (supp s) = ∑ σ ∈ s, sections ⊥ (V σ) e := by
  induction s using Finset.induction with
  | empty => simp
  | insert σ s out ih =>
    have line : c.count e V (supp {σ}) = sections ⊥ (V σ) e := by
      have := sections_tensor (e := e) (G.split {o}) (c.degGE (supp {σ})) (h.2 σ)
      rw [(c.on_sub _).left, (h.1 σ).right, c.val_line, inf_comm] at this
      rw [count, c.total_inf_supp h, sup_singleton, this, mul_div_cancel_left₀ _ c.unit_pos.ne']
    have apart := disjoint_singleton_left.2 out
    rw [sum_insert out, ← ih, ← line, insert_eq]
    exact le_antisymm ((c.count_le_add h apart le_rfl).trans (add_le_add (c.count_mono h inf_le_right) le_rfl))
      (supp_union {σ} s ▸ c.add_le_count h (supp_inf_supp apart))

omit [Fintype κ] [DecidableEq κ] in
theorem graph_inf {f} (hf : Carries f s t V V') (apart : Disjoint s t) (le : K ≤ supp s) : K.map (1 - f) ⊓ supp t = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨⟨x, hx, rfl⟩, mem⟩
  simp [eq_zero_of_mem_supp apart (le hx) (by simpa using add_mem mem (hf.mem (le hx)))]

theorem image_le (h : Off o V) {f} (hf : Carries f s t V V') (apart : Disjoint s t) (le : K ≤ supp s) :
    (c.total V ⊓ c.sub K ⊔ c.sub (K.map (1 - f))) ⊓ c.sub (supp t) ≤ c.total V' := by
  classical
  have key : c.total V ⊓ c.sub (supp s) ≤ c.total V' ⊓ c.sub (supp t) ⊔ c.sub ((supp s).map (1 - f)) := by
    rw [c.total_inf_supp h]
    refine Finset.sup_le fun σ mem => ?_
    have : supp {σ} ≤ supp (t.filter fun τ => V σ ≤ V' τ) ⊔ (supp s).map (1 - f) := fun x hx => by
      have hs := supp_mono (singleton_subset_iff.2 mem) hx
      refine Submodule.mem_sup.2 ⟨f x, mem_supp.2 fun τ ne => ?_, _, ⟨x, hs, rfl⟩, by simp⟩
      obtain ⟨hτ, σ', ne, le⟩ := hf x hs τ ne
      exact mem_filter.2 ⟨hτ, mem_singleton.1 (mem_supp.1 hx σ' ne) ▸ le⟩
    refine (inf_le_inf_left _ (c.sub_mono this)).trans ?_
    rw [c.inf_sub_sup (h.1 σ)]
    exact sup_le_sup (le_inf (c.inf_le_total (by simp)) (inf_le_right.trans (c.sub_mono (supp_mono (filter_subset ..)))))
      inf_le_right
  refine (inf_le_inf_right _ (sup_le ((inf_le_inf_left _ (c.sub_mono le)).trans key)
    ((c.sub_mono (Submodule.map_mono le)).trans le_sup_right))).trans ?_
  rw [sup_inf_assoc_of_le _ inf_le_right, ← map_inf, graph_inf hf apart le_rfl]
  simp

theorem count_le_of_agree (h : Off o V) (h' : Off o V') (h'' : Off o V'') {f g N} (hf : Carries f s t V V')
    (hg : Carries g s t V V'') (apart : Disjoint s t) (le : K ≤ supp s) (agree : ∀ x ∈ K, f x = g x)
    (ker : ∀ x ∈ K, f x = 0 → x ∈ N) (image : ∀ x ∈ K, f x ∈ K') :
    c.count e V K ≤ c.count e V N + c.count e (fun σ => V' σ ⊓ V'' σ) K' := by
  have inside : K.map f ≤ supp t := Submodule.map_le_iff_le_comap.2 fun x hx => hf.mem (le hx)
  refine (c.count_le_of_le_sup (K' := K.map f) (Γ := K.map (1 - f)) h (h'.inf h'') ?_ ?_).trans
    (add_le_add (c.count_mono h ?_) (c.count_mono (h'.inf h'') (Submodule.map_le_iff_le_comap.2 image)))
  · exact eq_bot_mono (inf_le_inf_left _ inside) (graph_inf hf apart le)
  · have same : K.map (1 - g) = K.map (1 - f) := SetLike.coe_injective (Set.image_congr fun x hx => by simp [agree x hx])
    have h₁ := c.image_le h hf apart le
    have h₂ := c.image_le h hg apart le
    have h₃ := c.sub_mono inside
    have h₄ : c.sub K ≤ c.sub (K.map f ⊔ K.map (1 - f)) :=
      c.sub_mono fun x hx => Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, by simp⟩
    have h₅ := inf_sup_assoc_of_le (c.sub (K.map f)) (le_sup_right : c.sub (K.map (1 - f)) ≤ c.total V ⊓ c.sub K ⊔ _)
    rw [same] at h₂
    rw [map_sup] at h₄
    rw [c.total_inf h' h'']
    refine (le_inf le_sup_left (inf_le_right.trans h₄)).trans (h₅.ge.trans (sup_le_sup_right ?_ _))
    exact le_inf ((inf_le_inf_left _ h₃).trans (le_inf h₁ h₂)) inf_le_right
  · rintro _ ⟨mem, x, hx, rfl⟩
    have : f x = 0 := eq_zero_of_mem_supp apart (le (by simpa using sub_mem hx mem)) (hf.mem (le hx))
    simpa [this] using ker x hx this

theorem count_le_of_map (h : Off o V) (h' : Off o V') {f N} (hf : Carries f s t V V') (apart : Disjoint s t)
    (le : K ≤ supp s) (ker : ∀ x ∈ K, f x = 0 → x ∈ N) (image : ∀ x ∈ K, f x ∈ K') :
    c.count e V K ≤ c.count e V N + c.count e V' K' := by
  simpa using c.count_le_of_agree (e := e) h h' h' hf hf apart le (fun _ _ => rfl) ker image

end Coords

end FontaineMazurTheory.Zeros.Koszul
