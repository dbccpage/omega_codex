import Gln.GaussianModel.Foundations.Nullstellensatz.Ultraproducts

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv Filter Topology Lin.Sub

variable {V V' V'' : ℕ → Type} {K L Ω Ω' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {n : ℕ} {S : Set Site}

def toFin (X : L.Sub ι) : L.Sub (Fin (Nat.card ι)) := X.reindex (Finite.equivFin ι)

def finMat (f : Mat ι κ) : Mat (Fin (Nat.card ι)) (Fin (Nat.card κ)) :=
  (Mat.pull (Finite.equivFin κ).symm).comp (f.comp (.pull (Finite.equivFin ι)))

theorem reindex_toFin (X : L.Sub ι) : (toFin X).reindex (Finite.equivFin ι).symm = X := by ext; simp [toFin]
theorem toFin_inj {X Y : L.Sub ι} : toFin X = toFin Y ↔ X = Y := ⟨fun h => by rw [← reindex_toFin X, h, reindex_toFin], congrArg _⟩
theorem toFin_inf (X Y : L.Sub ι) : toFin (X ⊓ Y) = toFin X ⊓ toFin Y := reindex_inf ..
theorem toFin_comap (f : Mat ι κ) (X : L.Sub κ) : toFin (X.comap f) = (toFin X).comap (finMat f) := by ext; simp [toFin, finMat]

theorem toFin_map (f : Mat ι κ) (X : L.Sub ι) : toFin (X.map f) = (toFin X).map (finMat f) := by
  conv_lhs => rw [← reindex_toFin X, toFin, reindex_eq_map, reindex_eq_map]
  simp only [finMat, ← Lin.Sub.map_map, Equiv.symm_symm]

@[simp] theorem rk_toFin [Ranked L] (X : L.Sub ι) : rk (toFin X) = rk X := rk_reindex ..
@[simp] theorem map_toFin (φ : Lax L Ω) (X : L.Sub ι) : φ (toFin X) = toFin (φ X) := φ.map_reindex ..
@[simp] theorem mem_toFin (P : Class L) {X : L.Sub ι} : P (toFin X) ↔ P X := ⟨fun h => reindex_toFin X ▸ P.reindex h, P.reindex⟩

variable [Sited K] [Sited L] [Sited Ω] [Sited Ω']

theorem fEmb_ext_fin {σ τ : SitedFieldEmbedding L Ω} (h : ∀ n (X : L.Sub (Fin n)), σ X = τ X) : σ = τ :=
  SitedFieldEmbedding.ext fun _ _ X => toFin_inj.1 (by simpa using h _ (toFin X))

theorem fEmb_congr {σ τ : SitedFieldEmbedding L Ω} (h : σ = τ) (X : L.Sub ι) : σ X = τ X := h ▸ rfl

def Family.image (σ : SitedFieldEmbedding Ω Ω') (B : Family V Ω) : Family V Ω' := fun n a => σ (B n a)

variable (Ω) in
abbrev Family.all : Family (ElementIndices Ω) Ω := fun _ X => X

@[simp] def Term.subst (f : ∀ n, V n → Term V' n) : ∀ {n}, Term V n → Term V' n
  | _, var a => f _ a
  | _, top => top
  | _, inf e e' => inf (e.subst f) (e'.subst f)
  | _, map m e => map m (e.subst f)
  | _, comap m e => comap m (e.subst f)
  | _, copy g e => copy g (e.subst f)

def TermValueList.subst (f : ∀ n, V n → Term V' n) (τ : TermValueList V') : TermValueList V := fun e => τ ⟨e.1, e.2.subst f⟩

def TermValueList.rename (f : ∀ n, V n → V' n) : TermValueList V' → TermValueList V := TermValueList.subst fun n a => .var (f n a)

def TermValueList.gap (τ : TermValueList V) (e e' : Term V n) : ℝ := τ ⟨n, e⟩ + τ ⟨n, e'⟩ - 2 * τ ⟨n, e.inf e'⟩

@[fun_prop] theorem TermValueList.continuous_subst (f : ∀ n, V n → Term V' n) : Continuous (TermValueList.subst f) := by unfold TermValueList.subst; fun_prop
@[fun_prop] theorem TermValueList.continuous_rename (f : ∀ n, V n → V' n) : Continuous (TermValueList.rename f) := TermValueList.continuous_subst _
@[fun_prop] theorem TermValueList.continuous_gap (e e' : Term V n) : Continuous fun τ : TermValueList V => τ.gap e e' := by unfold TermValueList.gap; fun_prop

variable (σ : SitedFieldEmbedding Ω Ω') (j : SitedFieldEmbedding K Ω) (B : Family V Ω) (B' : Family V' Ω)

@[simp] theorem Family.image_apply (a : V n) : B.image σ n a = σ (B n a) := rfl
omit [Sited Ω] in
@[simp] theorem Family.join_inl (a : V n) : B.join B' n (.inl a) = B n a := rfl
omit [Sited Ω] in
@[simp] theorem Family.join_inr (a : V' n) : B.join B' n (.inr a) = B' n a := rfl
@[simp] theorem Family.ofEmb_apply (j : Emb K Ω) (X : K.Sub (Fin n)) : Family.ofEmb j n X = j X := rfl

theorem Family.image_join : (B.join B').image σ = (B.image σ).join (B'.image σ) := by funext n a; cases a <;> rfl

@[simp] theorem Term.eval_image (e : Term V n) : e.eval (B.image σ) = σ (e.eval B) := by induction e <;> simp [*]

@[simp] theorem Term.eval_subst (f : ∀ n, V' n → Term V n) (e : Term V' n) : (e.subst f).eval B = e.eval fun n a => (f n a).eval B := by
  induction e <;> simp [*]

theorem Term.eval_mem {F : SubField Ω} {B : Family V Ω} (h : ∀ n a, F (B n a)) (e : Term V n) : F (e.eval B) := by
  induction e with
  | var a => exact h _ a
  | top => exact F.top
  | inf _ _ a b => exact F.inf a b
  | map _ _ a => exact F.map a
  | comap _ _ a => exact F.comap a
  | copy g _ a => exact F.perm_mem g a

@[simp] theorem Family.type_image : (B.image σ).type = B.type := by funext e; simp [type]
@[simp] theorem Family.subst_type (f : ∀ n, V' n → Term V n) : B.type.subst f = Family.type fun n a => (f n a).eval B := by
  funext e; simp [type, TermValueList.subst]
@[simp] theorem Family.rename_type (f : ∀ n, V' n → V n) : B.type.rename f = Family.type fun n a => B n (f n a) := B.subst_type _
@[simp] theorem Family.gap_type (e e' : Term V n) : B.type.gap e e' = dist (e.eval B) (e'.eval B) := by
  simp only [TermValueList.gap, type, Term.eval, dist_eq_rk]; linarith [rk_sup_add_inf (e.eval B) (e'.eval B)]

@[simp] theorem typeOver_image : typeOver (σ.comp j) (B.image σ) = typeOver j B := by
  rw [typeOver, typeOver, ← Family.type_image σ, Family.image_join]; rfl

def TermValueList.substOver (f : ∀ n, V' n → Term (SumIndex (ElementIndices K) V) n) : TermValueList (SumIndex (ElementIndices K) V) → TermValueList (SumIndex (ElementIndices K) V') :=
  TermValueList.subst fun n => Sum.elim (fun X => .var (.inl X)) (f n)

def TermValueList.restrict (i : SitedFieldEmbedding L K) (f : ∀ n, V' n → V n) : TermValueList (SumIndex (ElementIndices K) V) → TermValueList (SumIndex (ElementIndices L) V') :=
  TermValueList.rename fun n => Sum.map (fun X => i X) (f n)

omit [Sited K] in
@[fun_prop] theorem TermValueList.continuous_substOver (f : ∀ n, V' n → Term (SumIndex (ElementIndices K) V) n) : Continuous (TermValueList.substOver f) := TermValueList.continuous_subst _
@[fun_prop] theorem TermValueList.continuous_restrict (i : SitedFieldEmbedding L K) (f : ∀ n, V' n → V n) : Continuous (TermValueList.restrict i f) := TermValueList.continuous_subst _

@[simp] theorem substOver_typeOver (f : ∀ n, V' n → Term (SumIndex (ElementIndices K) V) n) :
    (typeOver j B).substOver f = typeOver j fun n a => (f n a).eval ((Family.ofEmb j.toEmb).join B) := by
  rw [TermValueList.substOver, typeOver, Family.subst_type, typeOver]; congr 1; funext n a; cases a <;> rfl

@[simp] theorem restrict_typeOver (i : SitedFieldEmbedding L K) (f : ∀ n, V' n → V n) :
    (typeOver j B).restrict i f = typeOver (j.comp i) fun n a => B n (f n a) := by
  rw [TermValueList.restrict, typeOver, Family.rename_type, typeOver]; congr 1; funext n a; cases a <;> rfl

theorem Term.tendsto_dist {I : Type*} {l : Filter I} {N : I → Lin} [∀ i, Sited (N i)] {B B' : ∀ i, Family V (N i)}
    (h : ∀ n a, Tendsto (fun i => dist (B i n a) (B' i n a)) l (𝓝 0)) (e : Term V n) :
    Tendsto (fun i => dist (e.eval (B i)) (e.eval (B' i))) l (𝓝 0) := by
  induction e with
  | var a => exact h _ a
  | top => simpa using tendsto_const_nhds
  | inf _ _ a b => exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_inf_inf ..) (by simpa using a.add b)
  | map _ _ a => exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_map_le ..) a
  | comap _ _ a => exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_comap_le ..) a
  | copy g _ a => simpa using a

@[fun_prop] theorem Term.continuous_eval (e : Term V n) : Continuous fun B : Family V Ω => e.eval B := by
  induction e <;> simp only [eval] <;> fun_prop

@[fun_prop] theorem Family.continuous_type : Continuous (Family.type : Family V Ω → _) := by unfold type; fun_prop

@[fun_prop] theorem continuous_typeOver : Continuous (typeOver j : Family V Ω → _) :=
  Family.continuous_type.comp <| continuous_pi fun n => continuous_pi fun a => by cases a <;> simp <;> fun_prop

theorem Family.tendsto_type_of_dist {I : Type*} {l : Filter I} {N : I → Lin} [∀ i, Sited (N i)] {B B' : ∀ i, Family V (N i)} {τ : TermValueList V}
    (t : Tendsto (fun i => (B i).type) l (𝓝 τ)) (h : ∀ n a, Tendsto (fun i => dist (B i n a) (B' i n a)) l (𝓝 0)) :
    Tendsto (fun i => (B' i).type) l (𝓝 τ) :=
  tendsto_pi_nhds.2 fun e => (tendsto_pi_nhds.1 t e).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_rk_sub_le ..) (e.2.tendsto_dist h))

variable (V) in
def TermValueList.box : Set (TermValueList V) := Set.univ.pi fun e => Set.Icc 0 e.1

theorem TermValueList.isCompact_box : IsCompact (TermValueList.box V) := isCompact_univ_pi fun _ => isCompact_Icc
theorem Family.type_mem_box : B.type ∈ TermValueList.box V := fun e _ => ⟨rk_nonneg _, (rk_le_card _).trans (by simp)⟩

def Family.field : SubField Ω := ⨆ n, ⨆ a, .single (B n a)

variable {B} {B' : Family V Ω'}

theorem Family.field_le {F : SubField Ω} : B.field ≤ F ↔ ∀ n a, F (B n a) := by simp [field]
@[simp] theorem Family.mem_field (n a) : B.field (B n a) := field_le.1 le_rfl n a

theorem Family.field_join (C : Family V' Ω) : (B.join C).field = B.field ⊔ C.field :=
  eq_of_forall_ge_iff fun F => by simp [field_le, forall_and]

theorem Family.field_ofEmb [Complete K] : (Family.ofEmb j.toEmb).field = j.range :=
  le_antisymm (field_le.2 fun _ => j.range_self) (j.range_le.2 fun _ _ X => by simpa using mem_field (B := .ofEmb j.toEmb) _ (toFin X))

theorem Family.field_all : (Family.all Ω).field = ⊤ := top_unique fun _ _ X _ => (mem_toFin _).1 (mem_field (B := .all Ω) _ (toFin X))

theorem Family.eq_of_type (h : B.type = B'.type) {e e' : Term V n} : e.eval B = e'.eval B ↔ e.eval B' = e'.eval B' := by
  rw [← dist_eq_zero, ← gap_type, h, gap_type, dist_eq_zero]

theorem Family.on_of_type (h : B.type = B'.type) {e : Term V n} : On S (e.eval B) → On S (e.eval B') :=
  fun ⟨T, l, c, f⟩ => ⟨T, l, c, fun g k => (eq_of_type h (e := .copy g e)).1 (f g k)⟩

theorem on_of_typeOver {j : SitedFieldEmbedding K Ω} {j' : SitedFieldEmbedding K Ω'} (h : typeOver j B = typeOver j' B') {a : V n} : On S (B n a) → On S (B' n a) :=
  Family.on_of_type h (e := .var (.inr a))

def Family.matching (h : B.type = B'.type) : Matching Ω Ω' where
  Rel X Y := ∃ e : Term V _, e.eval B = toFin X ∧ e.eval B' = toFin Y
  top := ⟨.top, rfl, rfl⟩
  inf := fun ⟨e, a⟩ ⟨e', b⟩ => ⟨e.inf e', by simp [toFin_inf, a, b]⟩
  map f _ _ := fun ⟨e, a⟩ => ⟨e.map (finMat f), by simp [toFin_map, a]⟩
  comap f _ _ := fun ⟨e, a⟩ => ⟨e.comap (finMat f), by simp [toFin_comap, a]⟩
  rk_eq := fun ⟨e, a⟩ => by simpa [type, a] using (congrFun h ⟨_, e⟩).symm

theorem Family.matching_perm (h : B.type = B'.type) (g) {X : Ω.Sub ι} {Y} : (matching h).Rel X Y → (matching h).Rel (perm g X) (perm g Y) :=
  fun ⟨e, a⟩ => ⟨.copy g e, by simp [a]⟩

theorem Family.matching_var (h : B.type = B'.type) (n a) : (matching h).Rel (B n a) (B' n a) := 
  ⟨.comap (.pull (Finite.equivFin _)) (.var a), rfl, rfl⟩

theorem Family.exists_term {X : Ω.Sub (Fin n)} (x : B.field X) {ε : ℝ} (pos : 0 < ε) : ∃ e : Term V n, dist X (e.eval B) < ε := by
  have l : B.field ≤ ⟨(matching (B := B) rfl).dom.closure, Class.closed_closure _, fun g _ x =>
      map_mem_closure (perm g).continuous x fun _ ⟨_, r⟩ => ⟨_, matching_perm _ g r⟩⟩ :=
    field_le.2 fun n a => Class.le_closure _ ⟨_, matching_var _ n a⟩
  obtain ⟨Y, ⟨_, e, a, -⟩, d⟩ := Class.closure_iff.1 (l x) ε pos
  exact ⟨.comap (.pull (Finite.equivFin _).symm) e, by rwa [Term.eval, a, ← reindex, reindex_toFin]⟩

theorem Family.exists_partialFieldEmb_of_type_eq [Complete Ω'] (h : B.type = B'.type) : ∃ σ : PartialFieldEmb B.field Ω', ∀ n a, σ (B n a) = B' n a := by
  let m := matching h
  have st {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} : m.dom X → m.dom (perm g X) := fun ⟨_, r⟩ => ⟨_, matching_perm _ g r⟩
  let F : SubField Ω := ⟨m.dom.closure, m.dom.closed_closure, fun g _ x => map_mem_closure (perm g).continuous x fun _ => st g⟩
  have l : B.field ≤ F := field_le.2 fun n a => Class.le_closure _ ⟨_, matching_var _ n a⟩
  obtain ⟨φ, e⟩ := m.exists_pEmb le_rfl
  have q {ι : Type} [Finite ι] {X : Ω.Sub ι} {Y} (r : m.Rel X Y) : φ.closure X = Y := (φ.closure_apply ⟨_, r⟩).trans (e r)
  refine ⟨PartialFieldEmb.restrict (N := F) ⟨φ.closure, fun g X x => ?_⟩ l, fun n a => q (matching_var h n a)⟩
  obtain ⟨Y, y, t⟩ := Class.closure_iff_seq.1 x
  have a := (φ.closure.tendsto_iff (.of_forall fun n => m.dom.le_closure (y n)) x).2 t
  have b := (φ.closure.tendsto_iff (.of_forall fun n => m.dom.le_closure (st g (y n))) (F.perm_mem g x)).2 (((perm g).continuous.tendsto _).comp t)
  refine tendsto_nhds_unique (b.congr fun n => ?_) (((perm g).continuous.tendsto _).comp a)
  obtain ⟨Z, r⟩ := y n
  rw [q (matching_perm h g r), Function.comp_apply, q r]

theorem exists_partialFieldEmb_over [Complete K] [Complete Ω'] {j : SitedFieldEmbedding K Ω} {j' : SitedFieldEmbedding K Ω'} (h : typeOver j B = typeOver j' B') :
    ∃ σ : PartialFieldEmb (j.range ⊔ B.field) Ω', (∀ {ι : Type} [Finite ι] (X : K.Sub ι), σ (j X) = j' X) ∧ ∀ n a, σ (B n a) = B' n a := by
  have := Family.exists_partialFieldEmb_of_type_eq h
  rw [Family.field_join, Family.field_ofEmb] at this
  obtain ⟨σ, e⟩ := this
  refine ⟨σ, fun X => toFin_inj.1 ?_, fun n a => e n (.inr a)⟩
  have := e _ (.inl (toFin X))
  simp only [Family.join_inl, Family.ofEmb_apply, map_toFin] at this
  exact (σ.map_reindex _ (SubField.sup_left (j.range_self X))).symm.trans this

theorem exists_fEmb_over [Complete Ω'] {j : SitedFieldEmbedding K Ω} {j' : SitedFieldEmbedding K Ω'} {B : Family (ElementIndices Ω) Ω'} (h : typeOver j (.all Ω) = typeOver j' B) :
    ∃ σ : SitedFieldEmbedding Ω Ω', σ.comp j = j' ∧ ∀ n X, σ X = B n X := by
  have := Family.exists_partialFieldEmb_of_type_eq h
  rw [Family.field_join, Family.field_all, sup_top_eq] at this
  obtain ⟨σ, e⟩ := this
  exact ⟨⟨σ.compEmb (.id Ω) fun _ _ _ => trivial, fun g _ => σ.map_perm g trivial⟩, fEmb_ext_fin fun n X => e n (.inl X), fun n X => e n (.inr X)⟩

variable {I : Type} {𝒰 : Ultrafilter I} {N : I → Lin} [∀ i, Sited (N i)] (Λ : SitedUltraproduct 𝒰 N Ω) [Λ.Termwise]

def SitedUltraproduct.family (B : ∀ i, Family V (N i)) : Family V Ω := fun n a => Λ.lim (B · n a)

variable {B : ∀ i, Family V (N i)} (h : ∀ n a, Families.supported N (B · n a))
include h

theorem SitedUltraproduct.lim_eval (e : Term V n) : Families.supported N (fun i => e.eval (B i)) ∧ Λ.lim (fun i => e.eval (B i)) = e.eval (Λ.family B) := by
  induction e with
  | var a => exact ⟨h _ a, rfl⟩
  | top => exact ⟨Families.top _, Λ.lim_top⟩
  | inf _ _ a b => exact ⟨Families.inf _ a.1 b.1, (Λ.lim_inf a.1 b.1).trans (by rw [a.2, b.2]; rfl)⟩
  | map f _ a => exact ⟨Families.map _ a.1, (Λ.lim_map f a.1).trans (by rw [a.2]; rfl)⟩
  | comap f _ a => exact ⟨Families.comap _ a.1, (Λ.lim_comap f a.1).trans (by rw [a.2]; rfl)⟩
  | copy g _ a => exact ⟨Families.perm_mem _ g a.1, (Λ.lim_perm g a.1).trans (by rw [a.2]; rfl)⟩

theorem SitedUltraproduct.tendsto_type : Tendsto (fun i => (B i).type) 𝒰 (𝓝 (Λ.family B).type) :=
  tendsto_pi_nhds.2 fun e => by simpa only [Family.type, (Λ.lim_eval h e.2).2] using Λ.tendsto_rk (Λ.lim_eval h e.2).1

theorem SitedUltraproduct.tendsto_typeOver (j : ∀ i, SitedFieldEmbedding K (N i)) : Tendsto (fun i => typeOver (j i) (B i)) 𝒰 (𝓝 (typeOver (Λ.into j) (Λ.family B))) := by
  have e : (Family.ofEmb (Λ.into j).toEmb).join (Λ.family B) = Λ.family fun i => (Family.ofEmb (j i).toEmb).join (B i) := by
    funext n a; cases a <;> rfl
  rw [typeOver, e]
  exact Λ.tendsto_type fun n => Sum.rec (fun X => supported_fEmb j (Families.supported_const X)) (h n)

omit h in
theorem isCompact_types (S : ∀ n, V n → Set Site) (c : ∀ n a, (S n a).Countable) :
    IsCompact {τ | ∃ (E : Extension K) (B : Family V E.Ω), (∀ n a, On (S n a) (B n a)) ∧ typeOver E.j B = τ} := by
  refine TermValueList.isCompact_box.of_isClosed_subset (isClosed_of_closure_subset fun τ m => ?_) fun _ ⟨_, _, _, e⟩ => e ▸ Family.type_mem_box _
  generalize q : {τ | ∃ (E : Extension K) (B : Family V E.Ω), (∀ n a, On (S n a) (B n a)) ∧ typeOver E.j B = τ} = A at m
  have := mem_closure_iff_comap_neBot.1 m
  choose E B o e using fun i : A × ℕ => q.ge i.1.2
  let l := (𝓝 τ).comap (Subtype.val : A → _) ×ˢ (atTop : Filter ℕ)
  have : Unbounded l := ⟨_, tendsto_snd⟩
  obtain ⟨Ω, _, _, Λ, _⟩ := exists_fUltra (.of l) fun i => (E i).Ω
  have p n a : Families.supported (fun i => (E i).Ω) (B · n a) := ⟨_, c n a, (o · n a)⟩
  refine q.le ⟨⟨Ω, Λ.into fun i => (E i).j⟩, Λ.family B, fun n a => Λ.on_lim (p n a) (.of_forall (o · n a)),
    tendsto_nhds_unique (Λ.tendsto_typeOver p _) ?_⟩
  simp only [e]
  exact (tendsto_comap.comp tendsto_fst).mono_left (Ultrafilter.of_le l)

end GaussianFoundations.Nullstellensatz
