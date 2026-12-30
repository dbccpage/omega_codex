import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.LimitPiecesTorsion

noncomputable section
namespace SteinbergForms.Absolute.Valued
open GaussianFoundations Lin.Sub Filter Topology
open GaussianFoundations.Laurent (Op)
open SteinbergRankThree.Bundles.DeFinettiTheory (stable exists_inducedHom mem_graph)
variable {R : Type} [Ring R] {N : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {s t : Set R}

def each (r : Op N) : N.Map ι ι :=
  ⟨fun v i => r (v i), inter fun i : ι => r.graph.comap (.pull (Sum.map (fun _ => i) fun _ => i)), by simp [Lin.Sub.Rel, mem_graph, funext_iff]⟩

@[simp] theorem each_apply (r : Op N) (v : ι → N.M) : each r v = fun i => r (v i) := rfl

@[simp] theorem app_each (r : Op N) (f : Mat ι κ) (v : ι → N.M) : (f.app fun i => r (v i)) = fun k => r (f.app v k) :=
  funext (f.app_natural (r : N.M →+ N.M) v)

variable (R) in
structure Mod where
  N : Lin
  [ranked : Ranked N]
  act : R →+* Op N
attribute [instance] Mod.ranked

abbrev Mod.comap (T : Mod R) (e : R →+* R) : Mod R := ⟨T.N, T.act.comp e⟩

variable (R ι) in
abbrev Subs := ∀ T : Mod R, T.N.Sub ι

inductive IsKernel (s : Set R) : ∀ {ι : Type} [Finite ι], Subs R ι → Prop
  | graph {a} : a ∈ s → IsKernel s fun T => (T.act a).graph
  | bot {ι : Type} [Finite ι] : IsKernel s (ι := ι) fun _ => ⊥
  | inf {ι : Type} [Finite ι] {K L : Subs R ι} : IsKernel s K → IsKernel s L → IsKernel s fun T => K T ⊓ L T
  | comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) {K : Subs R ι} : IsKernel s K → IsKernel s fun T => (K T).comap f

def IsFormula (s : Set R) (Y : Subs R ι) : Prop :=
  ∃ (μ : Type) (_ : Finite μ) (K : Subs R μ) (p : Mat μ ι), IsKernel s K ∧ Y = fun T => (K T).map p

variable {K Y Z : Subs R ι} {T : Mod R}

namespace IsKernel

theorem congr (h : IsKernel s K) (e : ∀ T v, v ∈ K T ↔ v ∈ Y T) : IsKernel s Y := funext (fun T => Lin.Sub.ext (e T)) ▸ h

theorem top : IsKernel s (ι := ι) fun _ => ⊤ := (bot.comap (0 : Mat ι ι)).congr (by simp)

theorem finsetInf {β : Type} (u : Finset β) {K : β → Subs R ι} (h : ∀ b, IsKernel s (K b)) : IsKernel s fun T => u.inf (K · T) := by
  induction u using Finset.cons_induction with
  | empty => exact top
  | cons b u _ k => simpa using (h b).inf k

protected theorem each {a} (m : a ∈ s) : IsKernel s fun T => (each (ι := ι) (T.act a)).graph :=
  have := Fintype.ofFinite ι
  (finsetInf .univ fun i : ι => (graph m).comap (.pull (Sum.map (fun _ => i) fun _ => i))).congr (by simp [mem_graph, Lin.Map.mem_graph, funext_iff])

protected theorem ker {a} (m : a ∈ s) : IsKernel s fun T => (each (ι := ι) (T.act a)).ker :=
  ((IsKernel.each (ι := ι) m).comap .inl).congr (by simp [Lin.Map.mem_graph, funext_iff])

theorem pull (h : IsKernel s K) (e : R →+* R) (l : Set.MapsTo e s t) : IsKernel t fun T => K (T.comap e) := by
  induction h with
  | graph m => exact graph (l m)
  | bot => exact bot
  | inf _ _ a b => exact a.inf b
  | comap f _ a => exact a.comap f

theorem mono (h : IsKernel s K) (l : s ⊆ t) : IsKernel t K := h.pull (.id R) l

theorem univ (h : IsKernel s K) : IsKernel .univ K := h.mono (by simp)

theorem lax_le (h : IsKernel s K) {T' : Mod R} (φ : Lax T.N T'.N) (e : ∀ a ∈ s, (T'.act a).graph = φ (T.act a).graph) : φ (K T) ≤ K T' := by
  induction h with
  | graph m => exact (e _ m).ge
  | bot => simp
  | inf _ _ a b => exact (φ.inf_le ..).trans (inf_le_inf a b)
  | comap f _ a => exact (φ.comap_le ..).trans (comap_mono f a)

theorem agree (h : IsKernel s K) {e e' : R →+* R} (f : ∀ a ∈ s, e a = e' a) (T : Mod R) : K (T.comap e) = K (T.comap e') :=
  (h.lax_le (T := T.comap e) (T' := T.comap e') (Hom.id _).toLax (by simp +contextual [f])).antisymm
    (h.lax_le (T := T.comap e') (T' := T.comap e) (Hom.id _).toLax (by simp +contextual [f]))

theorem formula (h : IsKernel s K) : IsFormula s K := ⟨ι, _, K, 1, h, by simp⟩

end IsKernel

namespace IsFormula
variable (h : IsFormula s Y)
include h

theorem congr (e : ∀ T v, v ∈ Y T ↔ v ∈ Z T) : IsFormula s Z := funext (fun T => Lin.Sub.ext (e T)) ▸ h

protected theorem map (f : Mat ι κ) : IsFormula s fun T => (Y T).map f := by
  obtain ⟨μ, _, K, p, k, rfl⟩ := h
  exact ⟨μ, _, K, f.comp p, k, by simp [Lin.Sub.map_map]⟩

theorem inf_comap {Z : Subs R κ} (z : IsFormula s Z) (f : Mat ι κ) : IsFormula s fun T => Y T ⊓ (Z T).comap f := by
  obtain ⟨μ, _, K, p, k, rfl⟩ := h
  obtain ⟨ν, _, L, q, l, rfl⟩ := z
  refine ⟨_, _, _, p.comp .fst, ((k.comap .fst).inf (l.comap .snd)).inf (.comap (q.comp .snd - f.comp (p.comp .fst)) .bot), ?_⟩
  ext T x
  simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_comap, (Equiv.sumArrowEquivProdArrow μ ν T.N.M).symm.surjective.exists]
  simp [Equiv.sumArrowEquivProdArrow, sub_eq_zero]; grind

protected theorem inf (z : IsFormula s Z) : IsFormula s fun T => Y T ⊓ Z T := by simpa using h.inf_comap z 1

protected theorem comap (f : Mat κ ι) : IsFormula s fun T => (Y T).comap f := by simpa using IsKernel.top.formula.inf_comap h f

protected theorem sup (z : IsFormula s Z) : IsFormula s fun T => Y T ⊔ Z T := by
  simp only [Lin.Sub.sup_eq_map]; exact ((h.comap _).inf (z.comap _)).map _

protected theorem image {a} (m : a ∈ s) : IsFormula s fun T => (each (T.act a)).image (Y T) :=
  (((h.comap .fst).inf (IsKernel.each m).formula).map .snd).congr fun T v => by rw [mem_map_snd]; simp [Lin.Sub.Rel, Lin.Map.mem_graph]

theorem pull (e : R →+* R) (l : Set.MapsTo e s t) : IsFormula t fun T => Y (T.comap e) := by
  obtain ⟨μ, _, K, p, k, rfl⟩ := h
  exact ⟨μ, _, _, p, k.pull e l, rfl⟩

theorem mono (l : s ⊆ t) : IsFormula t Y := h.pull (.id R) l

theorem univ : IsFormula .univ Y := h.mono (by simp)

theorem agree {e e' : R →+* R} (f : ∀ a ∈ s, e a = e' a) (T : Mod R) : Y (T.comap e) = Y (T.comap e') := by
  obtain ⟨μ, _, K, p, k, rfl⟩ := h
  exact congrArg _ (k.agree f T)

theorem mem {P : Class T.N} (m : ∀ a ∈ s, P (T.act a).graph) : P (Y T) := by
  obtain ⟨μ, _, K, p, k, rfl⟩ := h
  refine P.map ?_
  clear p
  induction k with
  | graph a => exact m _ a
  | bot => exact P.bot
  | inf _ _ a b => exact P.inf a b
  | comap f _ a => exact P.comap a

theorem exists_finset : ∃ u : Finset R, IsFormula u Y := by
  classical
  obtain ⟨μ, _, K, p, k, rfl⟩ := h
  suffices ∃ u : Finset R, IsKernel u K from this.imp fun _ k => ⟨μ, _, K, p, k, rfl⟩
  clear p
  induction k with
  | @graph a _ => exact ⟨{a}, .graph (by simp)⟩
  | bot => exact ⟨∅, .bot⟩
  | inf _ _ a b => obtain ⟨u, a⟩ := a; obtain ⟨v, b⟩ := b; exact ⟨u ∪ v, (a.mono (by simp)).inf (b.mono (by simp))⟩
  | comap f _ a => exact a.imp fun _ a => a.comap f

end IsFormula

variable (R) in
abbrev Code := Σ n, Finset (R × Mat (Fin n) (Unit ⊕ Unit))

def Mod.type (T : Mod R) (k : Code R) : ℝ := rk (k.2.inf fun e => (T.act e.1).graph.comap e.2)

instance : TopologicalSpace (Mod R) := .induced Mod.type inferInstance

theorem Mod.inducing : IsInducing (Mod.type (R := R)) := ⟨rfl⟩

theorem IsKernel.continuous (h : IsKernel s K) : Continuous fun T => rk (K T) := by
  classical
  obtain ⟨E, e⟩ : ∃ E : Finset (R × Mat ι (Unit ⊕ Unit)), ∀ T v, v ∈ K T ↔ ∀ e ∈ E, e.2.app v ∈ (T.act e.1).graph := by
    induction h with
    | @graph a _ => exact ⟨{(a, 1)}, by simp⟩
    | @bot ι _ =>
      have := Fintype.ofFinite ι
      exact ⟨Finset.univ.image fun i => (0, .pull fun _ => i), fun T v => by rw [Finset.forall_mem_image]; simp [mem_graph, funext_iff, eq_comm]⟩
    | inf _ _ a b => obtain ⟨u, a⟩ := a; obtain ⟨v, b⟩ := b; exact ⟨u ∪ v, fun T v => by rw [Finset.forall_mem_union, ← a, ← b]; rfl⟩
    | comap f _ a => obtain ⟨u, a⟩ := a; exact ⟨u.image fun e => (e.1, e.2.comp f), fun T v => by rw [Finset.forall_mem_image]; simp [a]⟩
  obtain ⟨n, ⟨a⟩⟩ := Finite.exists_equiv_fin ι
  refine ((continuous_apply (⟨n, E.image fun e => (e.1, e.2.comp (.pull a))⟩ : Code R)).comp Mod.inducing.continuous).congr fun T => ?_
  rw [← rk_reindex a]; refine congrArg rk ?_; ext; simp [e]

theorem IsFormula.continuous (h : IsFormula s Y) : Continuous fun T => rk (Y T) := by
  obtain ⟨μ, _, K, p, k, rfl⟩ := h
  exact (k.continuous.sub (k.inf (.comap p .bot)).continuous).congr fun T => by have := rk_exact p (K T); dsimp; linarith

theorem Mod.exists_limit {I : Type} (𝒰 : Ultrafilter I) (T : I → Mod R) : ∃ T', Tendsto T 𝒰 (𝓝 T') := by
  let Λ := ultra 𝒰 fun i => (T i).N
  choose f e using fun a => (Op.exists_graph (Γ := Λ.lim fun i => ((T i).act a).graph)).2
    ⟨by rw [← Λ.lim_map _ trivial]; simp, by rw [← Λ.lim_comap _ trivial]; simp⟩
  refine ⟨⟨_, .mk' ⟨⟨f, Op.graph_inj.1 (by simp [e, Op.graph_one, relOfMat])⟩, fun _ _ => Op.graph_inj.1 (by simp [e, Op.graph_mul, relComp, relSymm])⟩
    fun _ _ => Op.graph_inj.1 (by simp [e, Op.graph_add, relComp, relSymm, relProd, relOfMat])⟩, inducing.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun k => ?_)⟩
  simpa [type, RingHom.mk', e] using Λ.tendsto_rk fun i => k.2.inf fun e => ((T i).act e.1).graph.comap e.2

instance : CompactSpace (Mod R) := by
  refine ⟨Mod.inducing.isCompact_iff.2 (isCompact_iff_isCompact_univ.2 (isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_))⟩
  choose s _ e using fun x : Mod.type (R := R) '' .univ => x.2
  obtain ⟨t, h⟩ := Mod.exists_limit 𝒰 s
  refine ⟨⟨_, t, trivial, rfl⟩, trivial, tendsto_subtype_rng (f := id) |>.2 ?_⟩
  simpa only [Function.comp_def, e, id] using Mod.inducing.tendsto_nhds_iff.1 h

@[simp] theorem right_bot : (⊥ : N.Sub α).right ι = ⊥ := by ext; simp [funext_iff]

theorem lax_comap {S : Subquot N α} (b : S.bot = ⊥) (X : N.Sub ι) (f : Mat κ ι) : S.lax (X.comap f) = (S.lax X).comap f := by
  rw [S.lax_apply, S.lax_apply, ← S.induce_comap _ (by simp [b])]; congr 1; ext; simp

theorem lax_inf {S : Subquot N α} (b : S.bot = ⊥) (X Y : N.Sub ι) : S.lax (X ⊓ Y) = S.lax X ⊓ S.lax Y := by
  simp only [S.lax_apply]; rw [← S.induce_inf (by simp [b])]; congr 1; ext; simp [forall_and]

theorem Mod.exists_piece (T : Mod R) {B C : T.N.Sub α} (l : B ≤ C) (b : ∀ a, stable (T.act a) B) (c : ∀ a, stable (T.act a) C) :
    ∃ T' : Mod R, (∀ a, exc ((each (T.act a)).image C) B ≤ (rk C - rk B) * ‖T'.act a‖) ∧ ∀ ⦃ι : Type⦄ [Finite ι] ⦃K : Subs R ι⦄, IsKernel .univ K →
      (∀ ⦃κ : Type⦄ [Finite κ] (p : Mat ι κ), rk ((K T).tens C) - rk ((K T).tens B) - (rk (((K T).map p).tens C) - rk (((K T).map p).tens B)) ≤
        (rk C - rk B) * rk (K T' ⊓ ker p)) ∧ (B = ⊥ → rk C * rk (K T') = rk ((K T).tens C)) := by
  obtain rfl | l := l.eq_or_lt
  · exact ⟨T, fun a => by simpa using (excess_eq_zero₂.2 (Lin.Map.image_le_iff.2 fun v m => by simpa using b a v m)).le, by simp +contextual [tens]⟩
  let S : Subquot T.N α := ⟨B, C, l⟩
  obtain ⟨r, e⟩ := exists_inducedHom S T.act c b
  refine ⟨⟨_, r⟩, fun a => ?_, fun ι _ K k => ⟨fun κ _ p => ?_, fun z => ?_⟩⟩
  · have i : (each (T.act a)).image C ≤ C := Lin.Map.image_le_iff.2 fun v m => by simpa using c a v m
    have q (X Y : T.N.Sub α) : X.right Unit ⊓ Y.right Unit = (X ⊓ Y).right Unit := by ext; simp [forall_and]
    calc _ = S.size * rk (S.induce (((each (T.act a)).image C).right Unit)) := by
          rw [S.rk_induce, q, q, inf_eq_left.2 i, exc]; simp [S]; linarith [rk_sup_add_inf ((each (T.act a)).image C) B]
      _ ≤ _ := mul_le_mul_of_nonneg_left (rk_mono fun _ m => ?_) S.size_pos.le
    obtain ⟨t, n, rfl⟩ := S.mem_induce.1 m
    obtain ⟨u, m, q⟩ := Lin.Map.mem_image.1 (mem_right.1 n ())
    refine Lin.Sub.mem_map.2 ⟨S.cls (Sum.elim (fun _ => ⟨u, m⟩) t), (e a).1.ge (S.mem_induce.2 ⟨_, ?_, rfl⟩), by rw [← S.cls_app]; simp⟩
    exact mem_left.2 fun k => mem_graph.2 (congrFun q k)
  · have q {ι : Type} [Finite ι] (X : T.N.Sub ι) : rk (X.tens C) - rk (X.tens B) = S.size * rk (S.lax X) := (S.rk_induce _).symm
    rw [q, q, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ S.size_pos.le
    linarith [rk_mono (inf_le_inf_right (ker p) (k.lax_le (T' := ⟨_, r⟩) S.lax fun a _ => (e a).1)), rk_exact p (S.lax (K T)), rk_mono (S.lax.map_le (K T) p)]
  have : K ⟨_, r⟩ = S.lax (K T) := by
    induction k with
    | graph _ => exact (e _).1
    | bot => simp
    | inf _ _ a b => simp only [lax_inf (S := S) z, a, b]
    | comap f _ a => simp only [lax_comap (S := S) z, a]
  have q := S.rk_induce (X := (K T).left α)
  rw [Subquot.size, show S.bot = ⊥ from z] at q
  rw [this]; simpa [tens, S.lax_apply] using q

end SteinbergForms.Absolute.Valued
