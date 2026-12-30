import Gln.Reciprocity.FontaineMazur.Ground.Product.Filtration

noncomputable section

open Set MetricLattice CompleteMetricLattice

namespace FontaineMazurTheory

variable {ι ι' κ : Type*} [Countable ι] [Countable ι'] {s s' : Set ι} {i j : ι}

namespace IndexRelabelling

def of (s : Set ι) : Set ℕ := {n | ∃ i ∈ s, ∃ m, factor i m = n}

@[simp] theorem factor_mem_of {m : ℕ} : factor i m ∈ of s ↔ i ∈ s := by simp [of]

theorem of_mono (h : s ⊆ s') : of s ⊆ of s' := fun _ ⟨i, hi, e⟩ => ⟨i, h hi, e⟩

variable (ι) in
def spare (b : Bool) : ℕ ↪ ℕ := ⟨fun n => code ι (.inr b, n), fun _ _ h => by simpa using h⟩

@[simp] theorem factor_ne_spare {b : Bool} {m n : ℕ} : factor i m ≠ spare ι b n :=
  (code ι).injective.ne (by simp)

@[simp] theorem spare_notMem_of {b : Bool} {n : ℕ} : spare ι b n ∉ of s := by simp [of]

theorem agree_iff {f g : ℕ ↪ ℕ} : (∀ i ∈ s, (factor i).trans f = (factor i).trans g) ↔ EqOn f g (of s) :=
  ⟨fun h _ ⟨i, hi, m, e⟩ => e ▸ DFunLike.congr_fun (h i hi) m,
    fun h _ hi => DFunLike.ext _ _ fun _ => h (factor_mem_of.2 hi)⟩

theorem fixes_iff {f : ℕ ↪ ℕ} : Fixes s f ↔ ∀ n ∈ of s, f n = n := agree_iff (g := .refl ℕ)

theorem fixes_refl : Fixes s (.refl ℕ) := fun _ _ => rfl

theorem Fixes.mono {f : ℕ ↪ ℕ} (h : Fixes s' f) (le : s ⊆ s') : Fixes s f := fun i hi => h i (le hi)

theorem Fixes.trans {f g : ℕ ↪ ℕ} (hf : Fixes s f) (hg : Fixes s g) : Fixes s (f.trans g) :=
  fixes_iff.2 fun n h => by simp [fixes_iff.1 hf n h, fixes_iff.1 hg n h]

theorem Fixes.notMem {f : ℕ ↪ ℕ} (hf : Fixes s f) {n : ℕ} (h : n ∉ of s) : f n ∉ of s :=
  fun h' => h (f.injective (fixes_iff.1 hf _ h') ▸ h')

theorem keep_of_notMem {n : ℕ} (h : n ∉ of s) (b : Bool) : keep s b n = spare ι b n := if_neg h

theorem exists_glue {α : Type*} {a b : α → ℕ} (ha : a.Injective) (hb : b.Injective) (c : ℕ ↪ ℕ)
    (ne : ∀ x n, b x ≠ c n) : ∃ f : ℕ ↪ ℕ, (∀ x, f (a x) = b x) ∧ ∀ n ∉ range a, f n = c n := by
  have off (n) (h : n ∉ range a) : a.extend b c n = c n := Function.extend_apply' _ _ _ h
  refine ⟨⟨a.extend b c, fun m n e => ?_⟩, ha.extend_apply b c, off⟩
  obtain ⟨x, rfl⟩ | hm := em (m ∈ range a) <;> obtain ⟨y, rfl⟩ | hn := em (n ∈ range a)
  · rw [ha.extend_apply, ha.extend_apply] at e; rw [hb e]
  · rw [ha.extend_apply, off n hn] at e; exact (ne _ _ e).elim
  · rw [ha.extend_apply, off m hm] at e; exact (ne _ _ e.symm).elim
  · rw [off m hm, off n hn] at e; exact c.injective e

theorem exists_common {f g : ℕ ↪ ℕ} (agree : EqOn f g (of s)) :
    ∃ h k k' : ℕ ↪ ℕ, Fixes s k ∧ Fixes s k' ∧ k.trans h = f ∧ k'.trans h = g := by
  classical
  have : Infinite ↥(of s)ᶜ :=
    (infinite_of_injective_forall_mem (s := (of s)ᶜ) (spare ι false).injective (by simp)).to_subtype
  have : Infinite ↥(f '' of s)ᶜ := (infinite_of_injective_forall_mem (s := (f '' of s)ᶜ)
    (f.injective.comp (spare ι false).injective) (by simp)).to_subtype
  obtain ⟨e⟩ : Nonempty (↥(of s)ᶜ ≃ ↥(f '' of s)ᶜ) := inferInstance
  obtain ⟨h, eq⟩ := (Equiv.Set.compl (Equiv.Set.image f (of s) f.injective)).symm e
  exact ⟨h.toEmbedding, f.trans h.symm.toEmbedding, g.trans h.symm.toEmbedding,
    fixes_iff.2 fun n hn => h.symm_apply_eq.2 (eq ⟨n, hn⟩).symm,
    fixes_iff.2 fun n hn => h.symm_apply_eq.2 ((eq ⟨n, hn⟩).trans (agree hn)).symm, by ext; simp, by ext; simp⟩

theorem exists_relabel (σ : ι ↪ ι') : ∃ f : ℕ ↪ ℕ, ∀ i, (factor i).trans f = factor (σ i) :=
  (exists_glue (a := fun p : ι × ℕ => factor p.1 p.2) (b := fun p => factor (σ p.1) p.2)
    (fun _ _ => by simp [Prod.ext_iff]) (fun _ _ => by simp [Prod.ext_iff]) (spare ι' false) (by simp)).imp
    fun _ h i => DFunLike.ext _ _ fun m => h.1 (i, m)

def relabel (σ : ι ↪ ι') : ℕ ↪ ℕ := (exists_relabel σ).choose

@[simp] theorem factor_trans_relabel (σ : ι ↪ ι') (i : ι) : (factor i).trans (relabel σ) = factor (σ i) :=
  (exists_relabel σ).choose_spec i

@[simp] theorem relabel_factor (σ : ι ↪ ι') (i : ι) (m : ℕ) : relabel σ (factor i m) = factor (σ i) m :=
  DFunLike.congr_fun (factor_trans_relabel σ i) m

theorem fixes_relabel {σ : ι ↪ ι} (h : ∀ i ∈ s, σ i = i) : Fixes s (relabel σ) := fun i hi => by simp [h i hi]

theorem mapsTo_relabel (σ : ι ↪ ι') : MapsTo (relabel σ) (of s) (of (σ '' s)) := by
  rintro _ ⟨i, hi, m, rfl⟩; simpa

end IndexRelabelling

namespace Ground

variable {Λ : DepthSpace} {G : Ground Λ} {S S' T T' : G.Sub} {Y Z : G.Lat} {A B : Bundle Λ}

@[simp] theorem on_bot : G.IsSupportedOnFactors s ⊥ := fun _ _ => map_bot _

@[simp] theorem on_top : G.IsSupportedOnFactors s ⊤ := fun _ _ => map_top _

theorem IsSupportedOnFactors.compl (h : G.IsSupportedOnFactors s' T) (d : Disjoint s s') : G.IsSupportedOnFactors sᶜ T := h.mono d.subset_compl_left

protected theorem IsSupportedOnFactors.iSup {κ : Sort*} {S : κ → G.Sub} (h : ∀ k, G.IsSupportedOnFactors s (S k)) : G.IsSupportedOnFactors s (⨆ k, S k) :=
  fun f hf => (Embedding.sub_iSup ..).trans (iSup_congr fun k => h k f hf)

protected theorem IsSupportedOnFactors.iInf {κ : Sort*} {S : κ → G.Sub} (h : ∀ k, G.IsSupportedOnFactors s (S k)) : G.IsSupportedOnFactors s (⨅ k, S k) :=
  fun f hf => (Embedding.sub_iInf ..).trans (iInf_congr fun k => h k f hf)

theorem IsSupportedOnFactors.finsetSup {u : Finset κ} {S : κ → G.Sub} (h : ∀ k ∈ u, G.IsSupportedOnFactors s (S k)) : G.IsSupportedOnFactors s (u.sup S) :=
  Finset.sup_induction on_bot (fun _ h _ => h.sup) h

theorem IsSupportedOnFactors.finsetInf {u : Finset κ} {S : κ → G.Sub} (h : ∀ k ∈ u, G.IsSupportedOnFactors s (S k)) : G.IsSupportedOnFactors s (u.inf S) :=
  Finset.inf_induction on_top (fun _ h _ => h.inf) h

variable (G s) in
theorem isClosed_on : IsClosed {S | G.IsSupportedOnFactors s S} := by
  simp only [IsSupportedOnFactors, setOf_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_id

@[simp] theorem latOn_o : G.LatOn s G.o := fun _ _ => Embedding.lat_o _

theorem LatOn.mono (h : G.LatOn s Y) (le : s ⊆ s') : G.LatOn s' Y := fun f hf => h f (hf.mono le)

theorem LatOn.compl (h : G.LatOn s' Y) (d : Disjoint s s') : G.LatOn sᶜ Y := h.mono d.subset_compl_left

theorem LatOn.sup (hY : G.LatOn s Y) (hZ : G.LatOn s Z) : G.LatOn s (Y ⊔ Z) := fun f hf => by
  rw [map_sup, hY f hf, hZ f hf]

theorem LatOn.inf (hY : G.LatOn s Y) (hZ : G.LatOn s Z) : G.LatOn s (Y ⊓ Z) := fun f hf => by
  rw [map_inf, hY f hf, hZ f hf]

theorem LatOn.vadd (h : G.LatOn s Y) (δ : Λ) : G.LatOn s (δ +ᵥ Y) := fun f hf => by
  rw [Embedding.lat_vadd, h f hf]

theorem IsSupportedOnFactors.cut (hS : G.IsSupportedOnFactors s S) (hY : G.LatOn s Y) (hZ : G.LatOn s Z) : G.LatOn s (S.cut Y Z) := fun f hf => by
  rw [Embedding.lat_cut, hS f hf, hY f hf, hZ f hf]

theorem IsSupportedOnFactors.red (h : G.IsSupportedOnFactors s S) (δ : Λ) : G.LatOn s (S.red δ) := h.cut latOn_o (latOn_o.vadd _)

variable (G s) in
theorem isClosed_latOn : IsClosed {Y | G.LatOn s Y} := by
  simp only [LatOn, setOf_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_id

theorem IsSupportedOnFactors.rename_congr (h : G.IsSupportedOnFactors s S) {f g : ℕ ↪ ℕ} (agree : EqOn f g (IndexRelabelling.of s)) :
    (G.rename f).sub S = (G.rename g).sub S := by
  obtain ⟨_, k, k', hk, hk', rfl, rfl⟩ := IndexRelabelling.exists_common agree
  rw [← rename_rename_sub, ← rename_rename_sub, h k hk, h k' hk']

theorem LatOn.rename_congr (h : G.LatOn s Y) {f g : ℕ ↪ ℕ} (agree : EqOn f g (IndexRelabelling.of s)) :
    (G.rename f).lat Y = (G.rename g).lat Y := by
  obtain ⟨_, k, k', hk, hk', rfl, rfl⟩ := IndexRelabelling.exists_common agree
  rw [← rename_rename_lat, ← rename_rename_lat, h k hk, h k' hk']

protected theorem IsSupportedOnFactors.rename (h : G.IsSupportedOnFactors s S) {f : ℕ ↪ ℕ} {u : Set ι'} (maps : MapsTo f (IndexRelabelling.of s) (IndexRelabelling.of u)) :
    G.IsSupportedOnFactors u ((G.rename f).sub S) := fun _ hg =>
  (rename_rename_sub ..).trans (h.rename_congr fun _ hn => IndexRelabelling.fixes_iff.1 hg _ (maps hn))

protected theorem LatOn.rename (h : G.LatOn s Y) {f : ℕ ↪ ℕ} {u : Set ι'}
    (maps : MapsTo f (IndexRelabelling.of s) (IndexRelabelling.of u)) : G.LatOn u ((G.rename f).lat Y) := fun _ hg =>
  (rename_rename_lat ..).trans (h.rename_congr fun _ hn => IndexRelabelling.fixes_iff.1 hg _ (maps hn))

variable (G) in
def relabel (σ : ι ↪ ι') : Embedding G.toBundle G.toBundle := G.rename (IndexRelabelling.relabel σ)

theorem copy_trans_relabel (σ : ι ↪ ι') : (G.copy i).trans (G.relabel σ) = G.copy (σ i) := by
  simp [copy, relabel, ← rename_trans]

theorem copy₂_trans_relabel (σ : ι ↪ ι') (h : i ≠ j) :
    (G.copy₂ h).trans (G.relabel σ) = G.copy₂ (σ.injective.ne h) := by
  simp only [copy₂, relabel, ← rename_trans]
  congr 1; ext n; simp [IndexRelabelling.join_apply, apply_ite (IndexRelabelling.relabel σ)]

@[simp] theorem relabel_copy (σ : ι ↪ ι') : (G.relabel σ).sub ((G.copy i).sub S) = (G.copy (σ i)).sub S := by
  rw [← copy_trans_relabel]; rfl

@[simp] theorem relabel_copy_lat (σ : ι ↪ ι') : (G.relabel σ).lat ((G.copy i).lat Y) = (G.copy (σ i)).lat Y := by
  rw [← copy_trans_relabel]; rfl

@[simp] theorem relabel_copy_filt (σ : ι ↪ ι') (x) :
    (G.relabel σ).filt ((G.copy i).filt x) = (G.copy (σ i)).filt x := by
  rw [← copy_trans_relabel]; rfl

@[simp] theorem relabel_copy₂ (σ : ι ↪ ι') (h : i ≠ j) :
    (G.relabel σ).sub ((G.copy₂ h).sub S) = (G.copy₂ (σ.injective.ne h)).sub S := by
  rw [← copy₂_trans_relabel σ h]; rfl

protected theorem IsSupportedOnFactors.relabel (h : G.IsSupportedOnFactors s S) (σ : ι ↪ ι') : G.IsSupportedOnFactors (σ '' s) ((G.relabel σ).sub S) :=
  h.rename (IndexRelabelling.mapsTo_relabel σ)

protected theorem LatOn.relabel (h : G.LatOn s Y) (σ : ι ↪ ι') : G.LatOn (σ '' s) ((G.relabel σ).lat Y) :=
  h.rename (IndexRelabelling.mapsTo_relabel σ)

theorem IsSupportedOnFactors.relabel_eq (h : G.IsSupportedOnFactors s S) {σ : ι ↪ ι} (fix : ∀ i ∈ s, σ i = i) : (G.relabel σ).sub S = S :=
  h _ (IndexRelabelling.fixes_relabel fix)

theorem LatOn.relabel_eq (h : G.LatOn s Y) {σ : ι ↪ ι} (fix : ∀ i ∈ s, σ i = i) : (G.relabel σ).lat Y = Y :=
  h _ (IndexRelabelling.fixes_relabel fix)

theorem IsSupportedOnFactors.relabel_congr (h : G.IsSupportedOnFactors s S) {σ τ : ι ↪ ι'} (agree : EqOn σ τ s) :
    (G.relabel σ).sub S = (G.relabel τ).sub S :=
  h.rename_congr (IndexRelabelling.agree_iff.1 fun i hi => by simp [agree hi])

theorem IsSupportedOnFactors.relabel_relabel [Countable κ] (h : G.IsSupportedOnFactors s S) (σ : ι ↪ ι') (τ : ι' ↪ κ) :
    (G.relabel τ).sub ((G.relabel σ).sub S) = (G.relabel (σ.trans τ)).sub S :=
  (rename_rename_sub ..).trans (h.rename_congr (by rintro _ ⟨i, -, m, rfl⟩; simp))

variable (G) in
structure EmbOn (s : Set ι) (e : Embedding A G.toBundle) : Prop where
  sub : ∀ S, G.IsSupportedOnFactors s (e.sub S)
  lat : ∀ Y, G.LatOn s (e.lat Y)

theorem embOn_rename {f : ℕ ↪ ℕ} (h : ∀ n, f n ∈ IndexRelabelling.of s) : G.EmbOn s (G.rename f) :=
  have e (g) (hg : IndexRelabelling.Fixes s g) : f.trans g = f := DFunLike.ext _ _ fun n => IndexRelabelling.fixes_iff.1 hg _ (h n)
  ⟨fun _ g hg => by rw [rename_rename_sub, e g hg], fun _ g hg => by rw [rename_rename_lat, e g hg]⟩

variable (G) in
theorem embOn_copy (h : i ∈ s) : G.EmbOn s (G.copy i) := ⟨G.on_copy h, G.latOn_copy h⟩

variable (G) in
theorem embOn_copy₂ (h : i ≠ j) (hi : i ∈ s) (hj : j ∈ s) : G.EmbOn s (G.copy₂ h) :=
  embOn_rename fun n => by rw [IndexRelabelling.join_apply]; split_ifs <;> simpa

@[simp] theorem copy₂_lat_o (h : i ≠ j) : (G.copy₂ h).lat (G.tensor.lat Y G.o) = (G.copy i).lat Y :=
  G.tensorOn_lat_o _ _ _ Y

@[simp] theorem copy₂_o_lat (h : i ≠ j) : (G.copy₂ h).lat (G.tensor.lat G.o Y) = (G.copy j).lat Y :=
  G.tensorOn_o_lat _ _ _ Y

namespace EmbOn

variable {e : Embedding A G.toBundle} {f : Embedding B G.toBundle} (he : G.EmbOn s e) (hf : G.EmbOn sᶜ f)

include he in
theorem trans (g : Embedding B A) : G.EmbOn s (g.trans e) := ⟨fun _ => he.sub _, fun _ => he.lat _⟩

def tensor (_ : G.EmbOn s e) (_ : G.EmbOn sᶜ f) : Tensor A B G.toBundle := (G.split s).comap e f

@[simp] theorem tensor_left (S) : (he.tensor hf).left S = e.sub S := (he.sub S).left

@[simp] theorem tensor_right (T) : (he.tensor hf).right T = f.sub T := (hf.sub T).right

@[simp] theorem tensor_lat_o (Y) : (he.tensor hf).lat Y B.o = e.lat Y := by simpa [tensor] using (he.lat Y).left

@[simp] theorem tensor_o_lat (Z) : (he.tensor hf).lat A.o Z = f.lat Z := by simpa [tensor] using (hf.lat Z).right

end EmbOn

theorem IsSupportedOnFactors.val_sup (hS : G.IsSupportedOnFactors s S) (hT : G.IsSupportedOnFactors sᶜ T) : val (S ⊔ T) = val S + val T - val S * val T := by
  linarith [hS.val_inf hT, val_sup_add_val_inf S T]

theorem IsSupportedOnFactors.distributes (hS : G.IsSupportedOnFactors s S) (hT : G.IsSupportedOnFactors sᶜ T) (hT' : G.IsSupportedOnFactors sᶜ T') : Distributes S T T' := by
  simpa only [hS.left, hT.right, hT'.right] using (G.split s).distributes_left S T T'

theorem IsSupportedOnFactors.relVal_inf_sup (hS : G.IsSupportedOnFactors s S) (hS' : G.IsSupportedOnFactors s S') (hT : G.IsSupportedOnFactors sᶜ T) (hT' : G.IsSupportedOnFactors sᶜ T') :
    relVal (S ⊓ T) (S' ⊔ T') = relVal S S' * relVal T T' := by
  simpa only [hS.left, hS'.left, hT.right, hT'.right] using (G.split s).relVal_inf_sup S S' T T'

theorem IsSupportedOnFactors.inf_iSup {κ : Sort*} {T : κ → G.Sub} (hS : G.IsSupportedOnFactors s S) (hT : ∀ k, G.IsSupportedOnFactors sᶜ (T k)) :
    S ⊓ ⨆ k, T k = ⨆ k, S ⊓ T k := by
  simpa only [hS.left, (IsSupportedOnFactors.iSup hT).right, (hT _).right] using (G.split s).left_inf_right_iSup S T

theorem IsSupportedOnFactors.sup_iInf {κ : Sort*} {T : κ → G.Sub} (hS : G.IsSupportedOnFactors s S) (hT : ∀ k, G.IsSupportedOnFactors sᶜ (T k)) :
    S ⊔ ⨅ k, T k = ⨅ k, S ⊔ T k := by
  simpa only [hS.left, (IsSupportedOnFactors.iInf hT).right, (hT _).right] using (G.split s).left_sup_right_iInf S T

section Family

variable {s : κ → Set ι} {u : Finset κ} {S T : κ → G.Sub} (d : (u : Set κ).PairwiseDisjoint s)
include d

theorem IsSupportedOnFactors.compl_of_pairwiseDisjoint (h : ∀ k ∈ u, G.IsSupportedOnFactors (s k) (S k)) {a : κ} {v : Finset κ} (ha : a ∈ u)
    (le : v ⊆ u) (out : a ∉ v) : ∀ k ∈ v, G.IsSupportedOnFactors (s a)ᶜ (S k) :=
  fun k hk => (h k (le hk)).compl (d ha (le hk) fun e => out (e ▸ hk))

theorem relVal_finsetInf_finsetSup (hS : ∀ k ∈ u, G.IsSupportedOnFactors (s k) (S k)) (hT : ∀ k ∈ u, G.IsSupportedOnFactors (s k) (T k)) :
    relVal (u.inf S) (u.sup T) = ∏ k ∈ u, relVal (S k) (T k) := by
  classical
  refine u.induction_on' (by simp [relVal]) fun a v ha le out ih => ?_
  rw [Finset.inf_insert, Finset.sup_insert, Finset.prod_insert out, ← ih]
  exact (hS a ha).relVal_inf_sup (hT a ha) (.finsetInf (IsSupportedOnFactors.compl_of_pairwiseDisjoint d hS ha le out))
    (.finsetSup (IsSupportedOnFactors.compl_of_pairwiseDisjoint d hT ha le out))

theorem val_finsetInf (hS : ∀ k ∈ u, G.IsSupportedOnFactors (s k) (S k)) : val (u.inf S) = ∏ k ∈ u, val (S k) := by
  simpa [relVal] using relVal_finsetInf_finsetSup d hS (T := fun _ => ⊥) (by simp)

theorem one_sub_val_finsetSup (hS : ∀ k ∈ u, G.IsSupportedOnFactors (s k) (S k)) : 1 - val (u.sup S) = ∏ k ∈ u, (1 - val (S k)) := by
  simpa [relVal] using relVal_finsetInf_finsetSup d (S := fun _ => ⊤) (by simp) hS

end Family

variable (G) (u : Finset ι) (S T : ι → G.Sub)

theorem on_copy_self (S : G.Sub) : G.IsSupportedOnFactors {i} ((G.copy i).sub S) := G.on_copy (mem_singleton i) S

theorem relVal_inf_copy_sup_copy : relVal (u.inf fun i => (G.copy i).sub (S i)) (u.sup fun i => (G.copy i).sub (T i)) =
    ∏ i ∈ u, relVal (S i) (T i) := by
  rw [relVal_finsetInf_finsetSup (pairwiseDisjoint_singleton' _) (fun _ _ => G.on_copy_self _)
    fun _ _ => G.on_copy_self _]
  simp

theorem val_inf_copy : val (u.inf fun i => (G.copy i).sub (S i)) = ∏ i ∈ u, val (S i) := by
  simpa [relVal] using G.relVal_inf_copy_sup_copy u S ⊥

theorem one_sub_val_sup_copy : 1 - val (u.sup fun i => (G.copy i).sub (S i)) = ∏ i ∈ u, (1 - val (S i)) := by
  simpa [relVal] using G.relVal_inf_copy_sup_copy u ⊤ S

end Ground

end FontaineMazurTheory
