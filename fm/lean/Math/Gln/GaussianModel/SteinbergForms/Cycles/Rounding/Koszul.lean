import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.GenericSections
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.SheafCohomology

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Matrix GaussianFoundations Move Theory Finset
open Fintype (card)

variable {σ T : Type} {𝔅 : Bundles σ} {F G A B A' B' : Cx 𝔅} {n : ℕ}

def difference (V : (σ → ℝ) → ℝ) (l : List (σ → ℝ)) : (σ → ℝ) → ℝ := l.foldr (fun w V u => V (u + w) - V u) V

theorem difference_eq [DecidableEq T] (V) (w : T → σ → ℝ) {l : List T} (n : l.Nodup) (u) :
    difference V (l.map w) u = ∑ t ∈ l.toFinset.powerset, (-1) ^ #(l.toFinset \ t) * V (u + ∑ i ∈ t, w i) := by
  induction l generalizing u with
  | nil => simp [difference]
  | cons a l i =>
    rw [List.nodup_cons, ← List.mem_toFinset] at n
    change difference V (l.map w) _ - difference V (l.map w) u = _
    rw [i n.2, i n.2, List.toFinset_cons, sum_powerset_insert n.1, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t m => ?_
    have : a ∉ t := by grind
    rw [insert_sdiff_insert, sdiff_insert_of_notMem n.1, insert_sdiff_of_notMem _ this, card_insert_of_notMem (by grind), sum_insert this, add_assoc]; ring

namespace Theory
variable (K : Theory 𝔅)

theorem h_tensor_cone (x : A ⟶ B) : (K.tensor (cone x)).h F =
    K.ρ (𝟙 F ⊡ 𝟙 B) - K.ρ (𝟙 F ⊡ x) + ((K.tw 1 0).ρ (𝟙 F ⊡ 𝟙 A) - (K.tw 1 0).ρ (𝟙 F ⊡ x)) := by
  rw [h_tensor, h_cone, ← tw_tensor]; simp only [Theory.h, tensor_ρ, ← comm _ (𝟙 F)]

theorem h_cone_tensor (x : A ⟶ B) (y : A' ⟶ B') : (K.tensor (cone (x ⊡ y))).h F ≤ (K.tensor (cone x)).h (F ⊠ A') + (K.tensor (cone y)).h (F ⊠ B) := by
  have (K : Theory 𝔅) := K.frobenius (𝟙 F ⊡ x ⊡ 𝟙 _) (𝟙 F ⊡ 𝟙 _ ⊡ 𝟙 _) (𝟙 F ⊡ 𝟙 _ ⊡ y)
  simp only [tensor_comp, Category.id_comp, Category.comp_id] at this
  simp only [h_tensor_cone, ← tensor_id, assoc, ← right_comm _ (𝟙 F) _ (𝟙 A')]; linarith [this K, this (K.tw 1 0)]

theorem h_le_cells (h : ∀ i, (K.twist (-F.deg i) (𝔅.width (F.line i))).h 𝔅.unit ≤ 0) : K.h F ≤ 0 := by
  let e := Fintype.equivFin F.ι
  obtain ⟨wt, inj, s⟩ : ∃ wt, Function.Injective wt ∧ F.Sorted wt := ⟨fun i => e i + F.deg i * card F.ι, fun i j q => e.injective <| Fin.ext <| by
    simpa [Int.emod_eq_of_lt] using congrArg (· % (card F.ι : ℤ)) q, fun i j n => by have := (e j).2; simp only [(F.d_mem i j).2 n, add_mul]; omega⟩
  obtain ⟨n, b⟩ := Finite.exists_le fun i => (wt i).natAbs
  have (a : ℤ) (r : ℕ) : (K.tensor (s.part a (a + r))).h 𝔅.unit ≤ 0 := by
    induction r with
    | zero => exact (K.tensor_empty ⟨fun i => by have := i.2; omega⟩ _).le
    | succ r k =>
      refine ((K.tri (s.extension (b := a + r) (by omega) (by omega))).snd.ρ_le _).trans (add_nonpos k ?_)
      obtain z | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (s.part (a + r) (a + (r + 1 : ℕ))).ι
      · exact (K.tensor_empty z _).le
      have o j : j = i := Subtype.ext (inj (by have := i.2; have := j.2; omega))
      rw [K.tensor_pure (w := 𝔅.width (F.line i)) (n := F.deg i) ⟨fun j => o j ▸ rfl, fun j => o j ▸ rfl⟩]
      exact mul_nonpos_of_nonneg_of_nonpos (by simp) (h i)
  have := this (-n) (2 * n + 1)
  rwa [tensor_part _ _ fun i => by have := b i; omega, h_tensor, tensor_unit] at this

def tensors (l : List (Cx 𝔅)) : Theory 𝔅 := l.foldr (fun Z K => K.tensor Z) K

theorem regular_sequence {V} {w : T → σ → ℝ} (K : List T → Theory 𝔅) (y : ∀ t, free (𝔅.O 0) (Fin 1) 0 ⟶ free (𝔅.O (w t)) (Fin 1) 0) (nef : 0 ≤ w)
    (cons : ∀ t l, K (t :: l) = (K l).tensor (cone (y t))) (upper : ∀ l, ∀ u ≥ 0, ((K l).twist 0 u).h 𝔅.unit ≤ difference V (l.map w) u)
    (nil : ∀ j, ∀ u ≥ 0, ((K []).twist j u).h 𝔅.unit = if j = 0 then V u else 0) (l) :
    ∀ j, ∀ u ≥ 0, ((K l).twist j u).h 𝔅.unit = if j = 0 then difference V (l.map w) u else 0 := by
  induction l with
  | nil => exact nil
  | cons t l i =>
    intro j u p
    let ρ j := ((K l).twist j u).ρ (𝟙 𝔅.unit ⊡ y t)
    have z j (n : j ≠ 0) : ρ j = 0 := ((le_tensor_source ..).trans_eq (by simpa [tensor_pure _ (pure_free ..), n] using i j u p)).antisymm (nonneg ..)
    have e j : ((K (t :: l)).twist j u).h 𝔅.unit =
        ((K l).twist j (u + w t)).h 𝔅.unit - ρ j + (((K l).twist (j + 1) u).h 𝔅.unit - ρ (j + 1)) := by
      rw [cons, ← twist_tensor, h_tensor_cone]
      simp only [← tensor_ρ, tensor_pure _ (pure_free ..)]; simp [ρ, tw, ← Pi.zero_def]
    simp only [i _ u p, i _ _ (add_nonneg p (nef t))] at e
    have a := upper (t :: l) u p
    have b : 0 ≤ ((K (t :: l)).twist (-1) u).h 𝔅.unit := nonneg ..
    have d : difference V ((t :: l).map w) u = difference V (l.map w) (u + w t) - difference V (l.map w) u := rfl
    rw [e] at a b ⊢
    generalize ρ = r at a b z ⊢
    clear * - a b z d; grind

variable {K} in
theorem exists_product {t : ℝ} {w : σ → ℝ} (l : ∀ a, w a ∈ Set.Icc 0 t) (y : ∀ b, free (𝔅.O 0) (Fin 1) 0 ⟶ free (𝔅.O (bif b then w else fun s => t - w s)) (Fin 1) 0)
    (h : ∀ l : List Bool, l.length = n → ∀ F : Cx _, F.Born 0 → (K.tensors (l.map fun t => cone (y t))).h F ≤ 0) : ∃ s : Sec 𝔅 t 1, card s.B.ι = 1 ∧
    (∀ F : Cx 𝔅, F.Born 0 → ((tensor · (cone s.x))^[n] K).h F ≤ 0) ∧ ∀ (K : Theory 𝔅) {F G : Cx 𝔅} (f : F ⟶ G), K.rank f s ≤ (K.twist 0 w).ρ f := by
  refine ⟨⟨y true ⊡ y false, (pure_free ..).tensor (pure_free ..), (pure_free ..).tensor (pure_free ..) (by ext; simp), by simp⟩, rfl, ?_, fun K _ _ f => ?_⟩
  swap
  · grw [Theory.rank, Theory.assoc, le_tensor_source, le_tensor_target, tensor_pure _ (pure_free ..), tensor_pure _ (pure_free ..)]; simp
  dsimp only
  induction n generalizing K with
  | zero => exact h [] rfl
  | succ n i =>
    replace i b := i (K := K.tensor (cone (y b))) fun l e => by simpa [tensors] using h (l ++ [b]) (by simpa)
    simp only [Function.Commute.iterate_left (f := (Theory.tensor · _)) (g := (Theory.tensor · (cone (y _)))) (fun K => K.tensor_comm ..) n K] at i
    intro F b
    grw [Function.iterate_succ_apply', h_cone_tensor, i _ _ (b.tensor (u := 0) fun _ => by rw [width_O]; simp),
      i _ _ (b.tensor (u := 0) fun _ s => by rw [width_O]; simpa using (l s).1), add_zero]

end Theory

namespace Length
variable (ℓ : Length 𝔅) {k : ℤ}

theorem len_zero (F G : Cx 𝔅) : ℓ.len F.line (0 : Matrix G.ι _ _) = 0 := by
  have h (F G A B : Cx 𝔅) : ℓ.len F.line (0 : Matrix G.ι _ _) ≤ ℓ.len A.line (0 : Matrix B.ι _ _) :=
    ℓ.len_le (zero_mem (maps B G 0)) (zero_mem (maps A B 0)) (zero_mem (maps F A 0)) (by simp)
  have m := isMap (zero_mem (maps F G 0))
  have := (ℓ.blocks m m m).1
  rw [fromBlocks_zero] at this
  exact le_antisymm (by have := this.ge.trans (h (F.sum F) (G.sum G) F G); linarith) (by have := (h F G (F.sum F) (G.sum G)).trans this.le; linarith)

theorem len_nonneg {f} (h : f ∈ maps F G k) : 0 ≤ ℓ.len F.line f := (ℓ.len_zero F G).ge.trans (ℓ.len_le (zero_mem (maps G G 0)) h F.one_maps (by simp))

theorem len_add {f g} (a : f ∈ maps F G 0) (b : g ∈ maps F G 0) : ℓ.len F.line (f + g) ≤ ℓ.len F.line f + ℓ.len F.line g :=
  (ℓ.len_le (F := F.sum F) (mat_maps (desc (𝟙 G) (𝟙 G))) (blocks_maps a (zero_mem _) (zero_mem _) b) (mat_maps (lift (𝟙 F) (𝟙 F))) (by blocks [])).trans
    (ℓ.blocks (isMap a) (isMap b) (isMap b)).1.le

theorem h_unit {u v} (h : ℓ.len (fun _ => 𝔅.O u) (1 : Matrix Unit Unit _) = v) (j) : (ℓ.theory.twist j u).h 𝔅.unit = if j = 0 then v else 0 := by
  have z := ℓ.len_zero (free (𝔅.O u) Unit 0) 𝔅.unit
  rw [twist, h_tensor, tensor_unit, h_eq]; split_ifs <;> simp [Cx.proj, *]

def Full : Prop := ∀ (F G : Cx 𝔅), ∀ f ∈ maps F G 1, ∀ ε > 0, ∃ (L : _) (n : ℕ), 0 ≤ 𝔅.width L.1 ∧ ∃ h ∈ maps (free L (Fin n) 0) F 0, f * h = 0 ∧
  ((∀ i, F.deg i = 0) → ℓ.len F.line (1 : Matrix F.ι F.ι _) ≤ ℓ.len F.line f + ℓ.len (fun _ => L) h + ε)

theorem cells (full : ℓ.Full) (F : Cx 𝔅) {ε} (z : 0 < ε) : ∃ p : Part F, p.X.Born 0 ∧ (∀ i, p.X.deg i = 0) ∧ ℓ.theory.ρ (toMappingCone p.b) ≤ ε := by
  have o (i : (F.sorted.part 0 1).ι) : F.deg i = 0 := by have := i.2; omega
  let J : Matrix F.ι (F.sorted.part 0 1).ι 𝔅.R := submatrix 1 id Subtype.val
  have j : J ∈ maps _ F 0 := fun i k => F.one_maps i k
  have t : submatrix 1 Subtype.val id ∈ maps F (F.sorted.part 0 1) 0 := fun i k => F.one_maps i k
  have e : F.proj 0 * J = J := by ext i k; simp +contextual [J, Cx.proj, one_apply]; grind
  obtain ⟨L, n, nef, h, m, zero, l⟩ := full _ F _ (mul_maps F.d_maps j) ε z
  let b := hom _ (mul_maps j m) (by simpa [← Matrix.mul_assoc])
  refine ⟨⟨b⟩, fun _ => by simpa using Pi.le_def.1 nef, fun _ => rfl, ?_⟩
  have d (F : Cx 𝔅) (n) : F.d * F.proj n ∈ maps F F 1 := mul_maps F.d_maps (F.proj_maps n)
  have A := ℓ.len_le (g := F.proj 0) j (one_maps _) t (by
    ext i k; rw [Matrix.one_mul, mul_apply]
    by_cases p : F.deg i = 0
    · rw [Fintype.sum_eq_single ⟨i, by omega⟩ fun x n => by simp [J, one_apply]; grind]; simp [J, Cx.proj, diagonal_apply, one_apply, p]
    · rw [Fintype.sum_eq_zero _ fun x => by simp [J, one_apply]; grind]; simp [Cx.proj, diagonal_apply, p])
  have B := ℓ.len_le (g := F.d * J) F.one_maps (d F 0) j (by blocks [e])
  have u : (1 : Matrix F.ι F.ι _) ∈ maps F (F.shift (-1)) 1 := (fibre (𝟙 F)).mem
  have v : (1 : Matrix F.ι F.ι _) ∈ maps (F.shift (-1)) F (-1) := fun i j => Bundles.When.mono (F.one_maps i j) (by simp)
  have i : (1 : Matrix F.ι F.ι 𝔅.R).submatrix (fun i : (F.sorted.part 0 1).ι => i.1) id * J = 1 := by ext; simp [J, mul_apply, one_apply, Subtype.ext_iff]
  have C : ℓ.len (fun _ => L) h ≤ ℓ.bounds (fib b) := ℓ.len_le (A := free L (Fin n) 0) (cols_maps (mul_maps t v rfl) (zero_mem _)) (d (fib b) 0)
    (rows_maps (zero_mem _) (one_maps _)) (by rw [proj_glue]; blocks [b]; simp [← Matrix.mul_assoc, i, Cx.proj])
  have D : ℓ.bounds (F.shift (-1)) ≤ _ := ℓ.len_le (neg_mem u) (d F (-1)) v (by simp [proj_shift])
  linarith [l o, ℓ.h_eq F, ℓ.theory.exact (exact_cokernel₂ b), show ℓ.theory.ρ b = _ - _ - _ from rfl,
    show ℓ.bounds (free L (Fin n) 0) = 0 by simpa [bounds] using ℓ.len_zero (free L (Fin n) 0) (free L (Fin n) 0)]

end Length

namespace Placed
variable {𝒮 : Placed σ} (ℓ : Length 𝒮.bundles)

structure Regular (V : (σ → ℝ) → ℝ) (n : ℕ) : Prop where
  volume {L} : 1 ∈ 𝒮.Hom L L → 0 ≤ 𝒮.width L → ℓ.len (fun _ => L) (1 : Matrix Unit Unit _) = V (𝒮.width L)
  degree (l : List (σ → ℝ)) : l.length = n → (∀ w ∈ l, 0 ≤ w) → ∀ u ≥ 0, difference V l u = 0
  out {k : ℕ} (w : Fin k → σ → ℝ) : 0 ≤ w → ∃ (L : Fin k → 𝒮.Line) (U : Fin k → Set Site) (x : Fin k → 𝒮.R),
    (∀ i, 1 ∈ 𝒮.Hom (L i) (L i) ∧ 𝒮.width (L i) = w i ∧ 𝒮.sites (L i) ⊆ U i ∧ Supports (U i) (x i) ∧ x i ∈ 𝒮.Hom 1 (L i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧ ∀ E, 1 ∈ 𝒮.Hom E E → 0 ≤ 𝒮.width E → (∀ i, Disjoint (U i) (𝒮.sites E)) →
        V (𝒮.width E + ∑ i, w i) - ℓ.len (fun i => E * ∏ j ∈ univ.erase i, L j) (.of fun _ : Unit => x) ≤
          ∑ t : Finset (Fin k), (-1) ^ #tᶜ * V (𝒮.width E + ∑ i ∈ t, w i)

open GaussianFoundations.Laurent (Lies)

theorem _root_.SteinbergForms.Round.Move.exists_place {U V : Set Site} (a : U.Countable) (b : V.Countable) (d : Disjoint U V) : ∃ g : Move,
    ∀ {α : Type} [MulAction (Equiv.Perm Site) α] [Supported α] {x : α}, (Lies U x → g.act (left.act x) = x) ∧ (Lies V x → g.act (right.act x) = x) := by
  obtain ⟨p, h⟩ := (left.eventually_near a).exists
  obtain ⟨q, k⟩ := (right.eventually_near b).exists
  obtain ⟨g, u, v⟩ := Site.exists_glue₂ a b p q d (by rw [Set.image_congr h, Set.image_congr k]; apply disjoint_halves)
  refine ⟨⟨g.symm, g.symm.injective⟩, fun {α} _ _ x => ⟨?_, ?_⟩⟩ <;> rintro ⟨T, l, s⟩ <;>
    refine ((Move.action α).mul_smul ..).symm.trans ((Supports.act_eq s (p := 1) fun s m => g.eq_symm_apply.2 ?_).trans (one_smul ..))
  exacts [(u s (l m)).trans (h s (l m)), (v s (l m)).trans (k s (l m))]

theorem exists_koszul [DecidableEq T] {L : T → {L // 1 ∈ 𝒮.bundles.Hom L L}} {U : T → Set Site} (x : ∀ i, 𝒮.bundles.unit ⟶ free (L i) Unit 0)
    (h : ∀ i, (U i).Countable ∧ Lies (U i) (L i).1 ∧ Lies (U i) (mat (x i) () ())) (d : Pairwise fun i j => Disjoint (U i) (U j))
    (E : {L // 1 ∈ 𝒮.bundles.Hom L L}) (e : ∀ i, Disjoint (U i) (𝒮.sites E)) {l : List T} (n : l.Nodup) :
    ∃ (Z : Cx 𝒮.bundles) (o : Z.ι), (∀ K : Theory _, K.tensor Z = (K.tensors (l.map fun i => cone (x i))).tensor (free E Unit 0)) ∧
      (∀ i ≠ o, Z.deg i < 0) ∧ Z.deg o = 0 ∧ Z.line o = E * ∏ j ∈ l.toFinset, (L j).1 ∧
        ∀ i ∈ l, ∃ c, Z.deg c = -1 ∧ Z.line c = E * ∏ j ∈ l.toFinset.erase i, (L j).1 ∧ Z.d o c = mat (x i) () () := by
  induction l with
  | nil => exact ⟨free E Unit 0, (), by simp [tensors]⟩
  | cons a l i =>
    rw [List.nodup_cons] at n
    obtain ⟨Z, o, k, low, deg, line, row⟩ := i n.2
    let V := 𝒮.sites E ∪ ⋃ i ∈ l, U i
    obtain ⟨g, p⟩ := exists_place (h a).1 (V := V) ((𝒮.supports E).1.union (l.finite_toSet.countable.biUnion fun i _ => (h i).1))
      (by simpa [V, e] using fun i m => d (by grind))
    have sub {i} (m : i ∈ l) : U i ⊆ V := fun s k => .inr (Set.mem_biUnion m k)
    have A : g • left • (L a).1 = L a := p.1 (h a).2.1
    have B : g • left • mat (x a) () () = _ := p.1 (h a).2.2
    have C s (m : s ⊆ l.toFinset) : g • right • (E * ∏ j ∈ s, (L j).1 : 𝒮.bundles.Line) = E * ∏ j ∈ s, (L j).1 := by
      simp only [smul_mul', smul_prod']
      exact congrArg₂ _ (p.2 ⟨_, Set.subset_union_left, 𝒮.supports E⟩) (prod_congr rfl fun i k => p.2 ((h i).2.1.mono (sub (by simpa using m k))))
    refine ⟨(cone (x a) ⊠ Z).move g, (.inl (), o), fun K => by rw [tensor_move, tensor_tensor, k, tensor_comm]; rfl, ?_, by simpa, ?_, ?_⟩
    · rintro ⟨_ | _, i⟩ <;> have := low i <;> simp <;> grind
    · change g • (_ * right • Z.line o) = _
      rw [smul_mul', line, C _ le_rfl]; simp [A, n.1, mul_left_comm]
    refine List.forall_mem_cons.2 ⟨⟨(.inr (), o), by simpa, ?_, by simp [B, sgn]⟩, fun i m => ?_⟩
    · change g • (_ * right • Z.line o) = _
      rw [smul_mul', line, C _ le_rfl]; simp [n.1]
    obtain ⟨c, u, v, w⟩ := row i m
    have D : g • right • mat (x i) () () = _ := p.2 ((h i).2.2.mono (sub m))
    refine ⟨(.inl (), c), by simpa, ?_, by simp [sgn, w, D]⟩
    change g • (_ * right • Z.line c) = _
    rw [smul_mul', v, C _ (erase_subset ..), List.toFinset_cons, erase_insert_of_ne (by grind)]; simp [A, n.1, mul_left_comm]

variable {ℓ} {V : (σ → ℝ) → ℝ} (r : Regular ℓ V n)
include r

theorem Regular.top {k} (w : Fin k → σ → ℝ) (nef : 0 ≤ w) : ∃ (L : Fin k → _) (x : ∀ i, 𝒮.bundles.unit ⟶ free (L i) Unit 0), (∀ i, 𝒮.width (L i).1 = w i) ∧
    ∀ u ≥ 0, ((ℓ.theory.tensors ((List.finRange k).map fun i => cone (x i))).twist 0 u).h 𝒮.bundles.unit ≤ difference V ((List.finRange k).map w) u := by
  obtain ⟨L, U, x, h, d, bound⟩ := r.out w nef
  choose one width sites supp mem using h
  let y i : 𝒮.bundles.unit ⟶ free ⟨L i, one i⟩ Unit 0 := form (fun _ _ => x i) fun _ _ => mem i
  refine ⟨_, y, width, fun u p => ?_⟩
  obtain ⟨E, line, rfl, e⟩ : ∃ E, 1 ∈ 𝒮.Hom E E ∧ 𝒮.width E = u ∧ ∀ i, Disjoint (U i) (𝒮.sites E) := by
    obtain ⟨E, a, b⟩ := 𝒮.exists_line u
    obtain ⟨g, d⟩ := Site.exists_disjoint (𝒮.supports E).1 (Set.countable_iUnion fun i => (supp i).1)
    exact ⟨g • E, by simpa using 𝒮.smul_mem g a, by rwa [𝒮.width_smul], by simpa only [𝒮.sites_smul, Set.disjoint_iUnion_left] using d⟩
  obtain ⟨Z, o, same, low, deg, top, row⟩ := exists_koszul y (fun i => ⟨(supp i).1, ⟨_, sites i, 𝒮.supports _⟩, _, le_rfl, supp i⟩) d ⟨E, line⟩ e (List.nodup_finRange k)
  simp only [List.mem_finRange, true_imp_iff, List.toFinset_finRange] at row top
  choose c a b q using row
  have same := same ℓ.theory
  rw [tensor_pure (A := free (𝔅 := 𝒮.bundles) ⟨E, line⟩ Unit 0) (w := 𝒮.width E) (n := 0) _ ⟨fun _ => rfl, fun _ => rfl⟩] at same
  simp at same
  rw [← same, h_tensor, tensor_unit, ℓ.h_eq, difference_eq V w (List.nodup_finRange k)]
  let O : Cx 𝒮.bundles := free ⟨_, Z.one_mem o⟩ Unit (Z.deg o)
  let R : Cx 𝒮.bundles := ⟨Fin k, (Z.line <| c ·), (Z.deg <| c ·), 0, fun _ => Z.one_mem _, fun _ _ => zero_mem _, by simp⟩
  have π : submatrix 1 (fun _ => o) id ∈ maps Z O 0 := fun _ => Z.one_maps o
  have A := ℓ.len_le (g := Z.proj 0) (a := submatrix 1 id fun _ => o) (C := Z) (m := 0) (fun i _ => Z.one_maps i o) O.one_maps π (by
    ext i j; have := low i; simp [mul_apply, one_apply, Cx.proj, diagonal_apply, O]; grind)
  have B := ℓ.len_le (A := R) (g := .of fun _ => x) (b := submatrix 1 id c) (k := 0) π (mul_maps Z.d_maps (Z.proj_maps (-1)) rfl) (fun i _ => Z.one_maps i _) (by
    ext; simp [mul_apply, one_apply, Cx.proj, diagonal_apply, a, q, y])
  have W : 𝒮.width (Z.line o) = 𝒮.width E + ∑ i, w i := by
    rw [top, 𝒮.width_mul]; congr 1
    induction (univ : Finset (Fin k)) using Finset.induction; exact 𝒮.bundles.width_one; simp [𝒮.width_mul, *]
  have C := r.volume (Z.one_mem o) (W ▸ add_nonneg p (sum_nonneg fun i _ => nef i))
  simp only [R, O, b, C, W] at A B
  simp only [List.toFinset_finRange, powerset_univ, ← compl_eq_univ_sdiff]
  linarith [bound E line p e, ℓ.len_nonneg (mul_maps Z.d_maps (Z.proj_maps 0) rfl)]

theorem Regular.acyclic [Countable T] (rich : 𝒮.Rich) (w : T → σ → ℝ) (nef : 0 ≤ w) :
    ∃ y : ∀ t, free (𝒮.bundles.O 0) (Fin 1) 0 ⟶ free (𝒮.bundles.O (w t)) (Fin 1) 0, ∀ l : List T, l.length = n →
      ∀ F : Cx _, F.Born 0 → (ℓ.theory.tensors (l.map fun t => cone (y t))).h F ≤ 0 := by
  choose L x width top using fun l : List T => r.top (fun i => w (l.get i)) fun _ => nef _
  have (t : T) : ∃ y : free (𝒮.bundles.O 0) (Fin 1) 0 ⟶ free (𝒮.bundles.O (w t)) (Fin 1) 0, ∀ l i, l.get i = t →
      ∀ (K : Theory _) F, (K.tensor (cone y)).h F ≤ (K.tensor (cone (x l i))).h F := by
    have p (a : Σ l : List T, {i // l.get i = t}) : (free (L a.1 a.2) Unit 0).Pure (w t) 0 := ⟨fun _ => (width ..).trans (congrArg w a.2.2), fun _ => rfl⟩
    obtain ⟨y, g⟩ := rich.exists_generic (fun a : Σ l : List T, {i // l.get i = t} => x a.1 a.2) (fun _ => pure_unit) p
    refine ⟨form (fun i j => y i j) fun i j => (y i j).2, fun l i e K F => ?_⟩
    have g K := g ⟨l, i, e⟩ 1 1 rfl K (𝟙 F)
    simp only [h_tensor_cone, ← tensor_ρ, tensor_pure _ (p ⟨l, i, e⟩), tensor_pure _ (pure_free ..), tensor_unit]
    simp only [Fintype.card_unique, Nat.cast_one, one_mul, one_smul, neg_zero, twist_zero] at g ⊢; linarith [g K, g (K.tw 1 0)]
  choose y beats using this
  let K (l : List T) := ℓ.theory.tensors (l.map fun t => cone (y t))
  have upper (l) (u) (p : 0 ≤ u) : ((K l).twist 0 u).h 𝒮.bundles.unit ≤ difference V (l.map w) u := by
    have (m : List (Fin l.length)) : ∀ F, (K (m.map l.get)).h F ≤ (ℓ.theory.tensors (m.map fun i => cone (x l i))).h F := by
      induction m with
      | nil => exact fun _ => le_rfl
      | cons a m i => exact fun F => (beats _ l a rfl _ F).trans (by have := i (F ⊠ cone (x l a)); rwa [Theory.h, Theory.h, ← tensor_id] at this)
    have k := top l u p
    grw [h_twist, ← this, ← h_twist, ← Function.comp_def w, ← List.map_map, List.map_get_finRange] at k; exact k
  have key := regular_sequence K y nef (fun _ _ => rfl) upper fun j u p =>
    ℓ.h_unit ((r.volume (𝒮.bundles.O u).2 (p.trans_eq (width_O (𝔅 := 𝒮.bundles) u).symm)).trans (congrArg V (width_O (𝔅 := 𝒮.bundles) u))) j
  exact ⟨y, fun l e F b => (K l).h_le_cells fun i => by
    have p : 0 ≤ 𝒮.width (F.line i) := fun s => by simpa using b i s
    rw [key l _ _ p, r.degree _ (by simpa) (List.forall_mem_map.2 fun t _ => nef t) _ p]; simp⟩

theorem Regular.base (rich : 𝒮.Rich) (full : ℓ.Full) : ℓ.theory.Base n where
  cells F _ := ℓ.cells full F
  vanishes F h := by
    grw [ℓ.h_eq, ← ℓ.len_nonneg (mul_maps F.d_maps (F.proj_maps (-1)) rfl), show F.proj 0 = 0 by simp [Cx.proj, h]]; simp
  koszul t w _ l := by
    obtain ⟨y, h⟩ := r.acyclic rich (fun b => bif b then w else fun s => t - w s) (by rintro (_ | _) s; exacts [sub_nonneg.2 (l s).2, (l s).1])
    exact exists_product l y h

end Placed
end SteinbergForms.Round
