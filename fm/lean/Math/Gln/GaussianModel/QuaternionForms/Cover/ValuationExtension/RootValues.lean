import Gln.GaussianModel.QuaternionForms.Cover.ValuationExtension.ReducedPolynomialRoots
import Gln.GaussianModel.QuaternionForms.Cover.ValuationExtension.PartialSpecialisations

noncomputable section
namespace QuaternionForms.Extend
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Laurent.Converse Set Function Filter Topology

variable {F L E Δ ι : Type} [CField F] [OpField L] [OpField E] [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ]
  {ρ : OpAction Δ L} {φ : F →ₒ L}

theorem mem_toLin [Finite ι] (ψ : L →ₒ E) {X : (lin L).Sub ι} {w : ι → L} (h : w ∈ X) : (fun i => ψ (w i)) ∈ ψ.toLin X := by
  have mem {R : Type} [OpField R] (a : R) (u : Unit ⊕ Unit → R) : u ∈ (toOp R a).graph ↔ a * u (.inl ()) = u (.inr ()) := by
    change u ∈ (mulLeft a).graph ↔ _
    simp [graph_mulLeft, mem_line, Unique.forall_iff]
  have : (Lin.Sub.inter fun i => (toOp L (w i)).graph.comap (.pull (Sum.map id fun _ => i))).map .snd ≤ X := by
    rintro _ ⟨u, m, rfl⟩
    have m : ∀ i, w i * u (.inl ()) = u (.inr i) := by simpa [mem] using m
    convert mul_mem h (u (.inl ())) using 1; ext; simp [m]
  refine ψ.toLin.mono this ?_
  simp only [Hom.map_map, Hom.map_inter, Hom.map_comap, OpHom.toLin_graph]
  exact Lin.Sub.mem_map.2 ⟨Sum.elim 1 fun i => ψ (w i), by simp [mem], by ext; simp⟩

theorem exists_pack [Fintype ι] [DecidableEq ι] {k : Type} [OpField k] (j : k →ᵣ L) {c : ι → ι → k}
    (u : ∀ i j k l, c i j * c k l = if j = k then c i l else 0) (one : ∑ i, c i i = 1) (o : ι) {X : (lin L).Sub ι} (h : X ⫫ c) :
    ∃ a, Fintype.card ι * ‖a‖ = rk X ∧ (fun i => j (c o i) * a) ∈ X ∧ ∀ w : ι → L, w ∈ X → a ∣ ∑ i, j (c i o) * w i := by
  have u' i l m n (x : L) : j (c i l) * (j (c m n) * x) = if l = m then j (c i n) * x else 0 := by rw [← mul_assoc, ← map_mul, u]; split_ifs <;> simp
  have one' (x : L) : ∑ i, j (c i i) * x = x := by rw [← Finset.sum_mul, ← map_sum, one, map_one, one_mul]
  have left i l {w : ι → L} (m : w ∈ X) := left_mem (j.apart ((h.symm.apply i).apply l)).symm m
  let S k : (ι → L) →ₗ[Lᵐᵒᵖ] L := ⟨⟨fun w => ∑ i, j (c i k) * w i, by simp [mul_add, Finset.sum_add_distrib]⟩, by simp [Finset.sum_mul, mul_assoc]⟩
  have hS k w : S k w = ∑ i, j (c i k) * w i := rfl
  have inv : Involutive (LinearMap.pi S) := fun w => by ext; simp [hS, Finset.mul_sum, u', one']
  let Q : (lin L).Sub Unit := ⟨_, _, (fg_mod X).map (.pi fun _ => S o), rfl⟩
  have hQ (x : L) : (fun _ => x) ∈ Q ↔ ∃ w ∈ X, S o w = x := exists_congr fun w => and_congr_right' (funext_iff.trans Unique.forall_iff)
  have image : (mod X).map (.pi S) = mod (Q.pow ι) := by
    ext w
    simp only [mem_mod, Lin.Sub.mem_pow, hQ, Submodule.mem_map]
    refine ⟨fun ⟨x, m, e⟩ k => ⟨_, left o k m, by simp [← e, hS, u']⟩, fun m => ⟨_, ?_, inv w⟩⟩
    choose x m e using m
    convert sum_mem fun k (_ : k ∈ Finset.univ) => left k o (m k) using 1
    ext; simp [← e, hS, Finset.mul_sum, u']
  have r := dim_exact (fg_mod X) (.pi S)
  rw [LinearMap.ker_eq_bot.2 inv.injective, inf_bot_eq, show ⊥ = mod (⊥ : (lin L).Sub ι) from rfl, image] at r
  obtain ⟨a, e, -⟩ := exists_line Q
  obtain ⟨w, m, k⟩ := (hQ a).1 (e ▸ self_mem_line)
  refine ⟨a, by simpa [← rk_eq_dim, ← e] using r, by simpa [← k, hS, Finset.mul_sum, u'] using left o o m, fun w m => ?_⟩
  exact (mem_line.1 (e.ge ((hQ _).2 ⟨w, m, rfl⟩))).imp fun _ h => (h ()).symm

variable (F) in
theorem exists_units (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] (z : γ) :
    ∃ c : ι → ι → Const F, (∀ i j k l, c i j * c k l = if j = k then c i l else 0) ∧ ∑ i, c i i = 1 ∧ z ⫫ c := by
  obtain ⟨c, u, one, -⟩ := exists_matrix_units (Const F) ι
  obtain ⟨g, a⟩ := exists_apart_copy c z
  exact ⟨g • c, by simp [-smul_mul', ← smul_mul', u], by simp [← Finset.smul_sum, one], a.symm⟩

variable {β : Entire F →ᵣ E} {a : L} {b : E}

variable (ρ φ β a b) in
def AreValues (y : Partial (lin L) (lin E)) : Prop := ∀ {ι : Type} [Finite ι] {Y : (lin L).Sub ι} {X},
  y Y ≤ X ↔ ∀ (f : ι → Entire F) (g : 𝔖), (∀ᶠ d in 𝓝 1, (fun i => φ (f i) * ρ d (g • a)) ∈ Y) → (fun i => β (f i) * g • b) ∈ X

theorem IsRoot.exists_values (root : IsRoot φ β a b) (o : ρ.Over φ) : ∃ y, AreValues ρ φ β a b y := by
  have value (ι : Type) [Finite ι] (Y : (lin L).Sub ι) : ∃ Z : (lin E).Sub ι, rk Z ≤ rk Y ∧ ∀ X,
      Z ≤ X ↔ ∀ (f : ι → Entire F) (g : 𝔖), (∀ᶠ d in 𝓝 1, (fun i => φ (f i) * ρ d (g • a)) ∈ Y) → (fun i => β (f i) * g • b) ∈ X := by
    classical
    let col (p : (ι → Entire F) × 𝔖) := line fun i => β (p.1 i) * p.2 • b
    obtain ⟨Z, cl, le⟩ := Galois.exists_sum col {p | ∀ᶠ d in 𝓝 1, (fun i => φ (p.1 i) * ρ d (p.2 • a)) ∈ Y}
    refine ⟨Z, closure_minimal ?_ (isClosed_le continuous_rk continuous_const) cl, fun X => ⟨fun l f g m => l (le (f, g) m self_mem_line),
      fun h => closure_minimal (by rintro _ ⟨s, l, rfl⟩; exact Finset.sup_le fun p m => line_le.2 (h _ _ (l m))) isClosed_Iic cl⟩⟩
    rintro _ ⟨s, l, rfl⟩
    change rk (s.sup col) ≤ _
    obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι; · exact (rk_le_card _).trans (by simp)
    have := Fintype.ofFinite ι; have := Nonempty.intro i
    obtain ⟨c, u, one, ap⟩ := exists_units F ι (s.sup col, Y)
    obtain ⟨x, rx, mx, -⟩ := exists_pack (β.comp (entire F).ofConst) u one i (prod_apart.1 ap).1
    obtain ⟨y, ry, -, dy⟩ := exists_pack (φ.comp (Const.incl F)).toNHom u one i (prod_apart.1 ap).2
    have sums (s : Finset _) : ∀ w ∈ s.sup col, ∃ r : _ → E, ∀ i, w i = ∑ p ∈ s, β (p.1 i) * p.2 • b * r p := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons p s n ih =>
        simp only [Finset.sup_cons, Lin.Sub.mem_sup]
        rintro _ ⟨u, h, w, k, rfl⟩
        obtain ⟨r, e⟩ := ih w k
        obtain ⟨t, f⟩ := mem_line.1 h
        exact ⟨update r p t, fun i => by rw [Finset.sum_cons, update_self, f, Pi.add_apply, e]; congr! 3 with q m; rw [update_of_ne (by grind)]⟩
    obtain ⟨r, e⟩ := sums s _ mx
    rw [← rx, ← ry]; gcongr
    convert root.rank_le o (y := y) (fun p : s => ∑ k, (entire F).ofConst (c k i) * p.1.1 k) (·.1.2) (r ·)
      (eventually_all.2 fun p => Eventually.mono (l p.2) fun d m => ?_) using 2
    · calc x = ∑ k, β.comp (entire F).ofConst (c k i) * (β.comp (entire F).ofConst (c i k) * x) := by
            simp only [← mul_assoc, ← map_mul, u, ite_true, ← Finset.sum_mul, ← map_sum, one, map_one, one_mul]
        _ = _ := by
          simp only [e, ← Finset.sum_coe_sort s, Finset.mul_sum, map_sum, Finset.sum_mul]
          rw [Finset.sum_comm]; simp only [map_mul, mul_assoc, NHom.comp_apply]
    · rw [← CSubring.incl_apply]; simpa only [map_mul, map_sum, o.fixes, Finset.sum_mul, mul_assoc] using! dy _ m
  choose y r e using value
  have equi (ι : Type) [Finite ι] (g : 𝔖) (Y : (lin L).Sub ι) : y ι (perm g Y) ≤ perm g (y ι Y) := (e ..).2 fun f h m => by
    simpa [perm_eq, Pi.smul_def, mul_smul] using (e ι Y _).1 le_rfl (g⁻¹ • f) (g⁻¹ * h) (by simpa [perm_eq, Pi.smul_def, mul_smul] using m)
  refine ⟨⟨y _, fun {ι κ _ _ M X Y} l => (e ..).2 fun f g m => ?_, fun g X => (equi ..).antisymm ?_, r _⟩, e ..⟩
  · have nat {R : Type} [OpField R] (α : Entire F →ᵣ R) (x : R) : M.app (fun i => α (f i) * x) = fun k => α (M.app f k) * x :=
      funext (M.app_natural ((AddMonoidHom.mulRight x).comp α.toRingHom.toAddMonoidHom) f)
    rw [Lin.Sub.mem_comap, nat]
    exact (e ..).1 le_rfl _ _ (m.mono fun d h => (congrArg (· ∈ Y) (nat (φ.toNHom.comp (entire F).incl) _)).mp (l h))
  · simpa [← perm_mul] using (perm g).mono (equi _ g⁻¹ (perm g X))

theorem AreValues.graph_le {y} (h : AreValues ρ φ β a b y) (root : IsRoot φ β a b) (c : Entire F) : y (toOp L (φ c)).graph ≤ (toOp E (β c)).graph := by
  have mem {R : Type} [OpField R] (a : R) (u : Unit ⊕ Unit → R) : u ∈ (toOp R a).graph ↔ a * u (.inl ()) = u (.inr ()) := by
    change u ∈ (mulLeft a).graph ↔ _
    simp [graph_mulLeft, mem_line, Unique.forall_iff]
  refine h.2 fun f g m => ?_
  simpa [mem, sub_mul, sub_eq_zero, mul_assoc] using root ((IsPow.one (a, b)).smul g) (c * f (.inl ()) - f (.inr ()))
    (by simpa [mem, sub_mul, sub_eq_zero, mul_assoc] using m.self_of_nhds)

variable (ρ) in
def Reaches (y : Partial (lin L) (lin E)) [Finite ι] (A : (lin L).Sub ι) : Prop := ∀ Y, (∀ᶠ g in 𝓝 1, ρ.toAction g A ≤ Y) → rk A ≤ rk (y Y)

variable (ρ φ) in
theorem exists_reaches [Finite ι] (A : (lin L).Sub ι) :
    ∃ a, ∀ {E : Type} [OpField E] {β : Entire F →ᵣ E} {b y}, ‖a‖ ≤ ‖b‖ → AreValues ρ φ β a b y → (∀ d x, ρ d (φ x) = φ x) → Reaches ρ y A := by
  classical
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι; · exact ⟨0, fun _ _ _ _ _ => (rk_le_card _).trans (by simp)⟩
  have := Fintype.ofFinite ι; have := Nonempty.intro i
  obtain ⟨c, u, one, ap⟩ := exists_units F ι A
  obtain ⟨a, ra, ma, -⟩ := exists_pack (φ.comp (Const.incl F)).toNHom u one i ap
  refine ⟨a, fun {E _ β b y} l h fix Y n => ?_⟩
  let B := ρ.toAction.span {g | ρ.toAction g A ≤ Y} A
  obtain ⟨x, rx, -, dx⟩ := exists_pack (β.comp (entire F).ofConst) u one i (X := y B) (ap.imp fun _ k => ⟨y.on_apply (ρ.toAction.on_span k.1), k.2⟩)
  obtain ⟨t, e⟩ := dx _ <| h.1 le_rfl (fun k => (entire F).ofConst (c i k)) 1 <| ((continuous_inv.tendsto' 1 1 inv_one).eventually n).mono fun d m =>
    ρ.toAction.le_span (g := d⁻¹) m (by simpa [fix] using mem_toLin (ρ d) ma)
  simp only [← NHom.comp_apply, ← mul_assoc, ← map_mul, u, ite_true, ← Finset.sum_mul, ← map_sum, one, map_one, one_mul, one_smul] at e
  refine le_trans ?_ (rk_mono (y.mono (show B ≤ Y from ρ.toAction.span_le_iff.2 fun _ => id)))
  rw [← ra, ← rx]; gcongr
  exact l.trans (e ▸ rank_mul_le_left ..)

theorem exists_point (o : ρ.Over φ) (z : Special F E) : ∃ (E' : Type) (_ : OpField E') (j : E →ₒ E') (x : Galois.Point (lin L) (lin E')),
    ∀ c : Entire F, x (toOp L (φ c)).graph = (toOp E' (j (z c))).graph := by
  choose K _ j b l root using exists_root o z
  choose y values using fun a => (root a).exists_values o
  let I := Σ' (ι : Type) (_ : Finite ι) (A : (lin L).Sub ι), ρ.toAction.Tame A
  let S : I → Set L := fun ⟨_, _, A, _⟩ => {a | Reaches ρ (y a) A}
  have : (⨅ i, 𝓟 (S i)).NeBot := by
    refine iInf_neBot_of_directed (fun ⟨ι, _, A, s⟩ ⟨κ, _, B, t⟩ => ⟨⟨_, _, _, s.prod t⟩, ?_⟩) fun ⟨_, _, A, _⟩ =>
      principal_neBot_iff.2 ((exists_reaches ρ φ A).imp fun a h => h (l a) (values a) o.fixes)
    have k {a} (h : Reaches ρ (y a) (A.prod B)) {X Y} (p : ∀ᶠ g in 𝓝 1, ρ.toAction g A ≤ X) (q : ∀ᶠ g in 𝓝 1, ρ.toAction g B ≤ Y) :
        rk A + rk B ≤ rk (y a X) + rk (y a Y) := (rk_prod A B).ge.trans <| (h _ <| (p.and q).mono fun g h => by
          rw [Lax.map_prod]; exact fun w m => Lin.Sub.mem_prod.2 ((Lin.Sub.mem_prod.1 m).imp (h.1 ·) (h.2 ·))).trans ((y a).rk_prod_le X Y)
    refine ⟨?_, ?_⟩ <;> refine principal_mono.2 fun a h X p => le_of_forall_pos_le_add fun ε e => ?_
    · obtain ⟨Y, r, q⟩ := t ε e; linarith [k h p q, (y a).rk_le Y]
    · obtain ⟨Y, r, q⟩ := s ε e; linarith [k h q p, (y a).rk_le Y]
  obtain ⟨E', _, k, w, lim⟩ := Partial.exists_limit j y (⨅ i, 𝓟 (S i))
  have reach {ι : Type} [Finite ι] {A : (lin L).Sub ι} (t : ρ.toAction.Tame A) : Reaches ρ w A := fun Y n =>
    (lim Y).1 _ (mem_iInf_of_mem (⟨ι, ‹_›, A, t⟩ : I) fun a (h : Reaches ρ (y a) A) => h Y n)
  obtain ⟨x, le⟩ := w.exists_point fun X ε e => by
    obtain ⟨A, t, -, d⟩ := ρ.toAction.exists_tame (on_univ X) (half_pos e)
    obtain ⟨Y, r, n⟩ := t _ (half_pos e)
    have := dist_of_le (show A ≤ Y by simpa only [Galois.Action.one_apply] using n.self_of_nhds)
    exact ⟨Y, by linarith [dist_triangle X A Y, dist_comm X Y], by linarith [reach t Y n]⟩
  refine ⟨E', _, k, x, fun c => ?_⟩
  have fix g : ρ.toAction g (toOp L (φ c)).graph = (toOp L (φ c)).graph := by simp [o.fixes]
  have r := reach (ρ.toAction.tame_of_fixed (ρ.toAction.fixed_apply.2 fix)) _ (.of_forall fun g => (fix g).le)
  rw [← eq_of_le_of_rk_le (le (toOp L (φ c)).graph) (by simpa using r), ← OpHom.toLin_graph k]
  exact eq_of_le_of_rk_le ((lim _).2 _ fun a => by simpa using AreValues.graph_le (values a) (root a) c) (by simpa using r)

end QuaternionForms.Extend
