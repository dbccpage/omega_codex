import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Fibre
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Support

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {A B : K.Sub ι} {Y Z : K.Mod ι} {F : K.Res.Sub ι} {S U : Set Site} {t : ℝ}

theorem exists_red_le (h : F ≤ red B) : ∃ X ≤ B, red X = F := by
  obtain ⟨C, -, c⟩ := rich_top.exists_isCompl (auxiliaryOperator_top (X := red B))
  obtain ⟨C, rfl⟩ := red_surjective C
  obtain ⟨X, rfl⟩ := red_surjective F
  have e := red_sup_of_disjoint' (c.disjoint.mono_left h)
  refine ⟨(X ⊔ C) ⊓ B, inf_le_right, ?_⟩
  rw [red_inf_of_codisjoint' (e ▸ c.symm.codisjoint.mono_left le_sup_right), e, sup_inf_assoc_of_le _ h, c.symm.inf_eq_bot, sup_bot_eq]

theorem exists_lift_ge (l : lat A ≤ Y) (h : red A ≤ F) (h' : F ≤ fib Y) : ∃ X, A ≤ X ∧ lat X ≤ Y ∧ red X = F := by
  obtain ⟨C, -, c, d, e, -⟩ := rich_top.exists_compl_in (auxiliaryOperator_top (X := red A)) (N := F) trivial
  obtain ⟨B, b, r⟩ := exists_lat_le Y
  obtain ⟨C, m, rfl⟩ := exists_red_le (r ▸ c.trans h')
  have r := red_sup_of_disjoint' (disjoint_iff.2 d)
  exact ⟨A ⊔ C, le_sup_left, lat_sup r ▸ sup_le l ((lat_mono m).trans b), by rwa [inf_eq_left.2 h, ← r] at e⟩

theorem exists_lift (h : F ≤ fib Y) : ∃ X, lat X ≤ Y ∧ red X = F := by simpa using exists_lift_ge (A := ⊥) (by simp) (by simp) h

theorem exists_red_between (l : A ≤ B) (h : red A ≤ F) (h' : F ≤ red B) : ∃ X, A ≤ X ∧ X ≤ B ∧ red X = F := by
  simpa using exists_lift_ge (Y := sub B) (by simpa) h (by simpa)

theorem exists_lift_fresh (cS : S.Countable) (cU : U.Countable) (y : Lies S Y) (o : On S F) (h : F ≤ fib Y) :
    ∃ (X : K.Sub ι) (T : Set Site), T.Countable ∧ Disjoint S T ∧ Disjoint U T ∧ On (S ∪ T) X ∧ lat X ≤ Y ∧ red X = F := by
  obtain ⟨X, l, e⟩ := exists_lift h
  obtain ⟨g, T, f, c, d, d', x⟩ := exists_perm_fresh cS cU X
  exact ⟨_, T, c, d, d', x, by simpa [Lies.fixed y f] using (move g).mono l, by simp [e, On.fixed o f]⟩

theorem exists_fib_between (l : Z ≤ Y) (h : fib Z ≤ F) (h' : F ≤ fib Y) : ∃ M, Z ≤ M ∧ M ≤ Y ∧ fib M = F :=
  let ⟨X, m, e⟩ := exists_lift h'; ⟨Z ⊔ lat X, le_sup_left, sup_le l m, by simp [fib_sup', e, h]⟩

theorem exists_red_chain {J : Type*} [LinearOrder J] {F : J → K.Res.Sub ι} (m : Monotone F) (l : A ≤ B) (h : ∀ j, red A ≤ F j ∧ F j ≤ red B) :
    ∃ X : J → K.Sub ι, Monotone X ∧ ∀ j, A ≤ X j ∧ X j ≤ B ∧ red (X j) = F j := by
  let P := {X : K.Sub ι // A ≤ X ∧ X ≤ B ∧ ∃ j, red X = F j}
  obtain ⟨c, ch, mx⟩ : ∃ c : Set P, IsMaxChain (· ≤ ·) c := ⟨_, maxChain_spec⟩
  have le {X Y : P} (x : X ∈ c) (y : Y ∈ c) (r : red X.1 ≤ red Y.1) : X.1 ≤ Y.1 := (ch.total x y).elim id fun h => (eq_of_le_of_red_le' h r).ge
  suffices ∀ j, ∃ X ∈ c, red X.1 = F j by
    choose X x e using this
    exact ⟨fun j => (X j).1, fun i j h => le (x i) (x j) (by simpa [e] using m h), fun j => ⟨(X j).2.1, (X j).2.2.1, e j⟩⟩
  intro j
  have ch' (p : P → Prop) : IsChain (· ≤ ·) (Subtype.val '' {X ∈ c | p X}) := by
    rintro _ ⟨X, x, rfl⟩ _ ⟨Y, y, rfl⟩ -; exact ch.total x.1 y.1
  let lo := insert A (Subtype.val '' {X ∈ c | red X.1 ≤ F j})
  let hi := insert B (Subtype.val '' {X ∈ c | F j ≤ red X.1})
  have cl : IsChain (· ≤ ·) lo := (ch' _).insert (by rintro _ ⟨X, -, rfl⟩ -; exact .inl X.2.1)
  have ci : IsChain (· ≤ ·) hi := (ch' _).insert (by rintro _ ⟨X, -, rfl⟩ -; exact .inr X.2.2.1)
  obtain ⟨X, a, b, e⟩ := exists_red_between (A := ⨆ X : lo, X.1) (B := ⨅ X : hi, X.1) (F := F j)
    (by
      refine iSup_le fun ⟨X, x⟩ => le_iInf fun ⟨Y, y⟩ => ?_
      obtain rfl | ⟨X, x, rfl⟩ := x <;> obtain rfl | ⟨Y, y, rfl⟩ := y
      exacts [l, Y.2.1, X.2.2.1, le x.1 y.1 (x.2.trans y.2)])
    (by rw [red.map_iSup cl.directedOn.directed_val, iSup_le_iff]; rintro ⟨_, rfl | ⟨X, x, rfl⟩⟩; exacts [(h j).1, x.2])
    (by
      rw [red.map_iInf (IsChain.directedOn (r := (· ≥ ·)) ci.symm).directed_val, le_iInf_iff]
      rintro ⟨_, rfl | ⟨X, x, rfl⟩⟩; exacts [(h j).2, x.2])
  simp only [iSup_le_iff, le_iInf_iff, Subtype.forall] at a b
  let X' : P := ⟨X, a _ (.inl rfl), b _ (.inl rfl), j, e⟩
  refine ⟨X', mx (ch.insert fun Y y _ => ?_) (Set.subset_insert X' c) ▸ Set.mem_insert .., e⟩
  obtain ⟨i, r⟩ := Y.2.2.2
  exact (le_total j i).imp (fun k => b _ (.inr ⟨Y, ⟨y, (m k).trans r.ge⟩, rfl⟩)) fun k => a _ (.inr ⟨Y, ⟨y, r.trans_le (m k)⟩, rfl⟩)

theorem exists_lift_chain {J : Type*} [LinearOrder J] {F : J → K.Res.Sub ι} (m : Monotone F) (h : ∀ j, F j ≤ fib Y) :
    ∃ X : J → K.Sub ι, Monotone X ∧ ∀ j, lat (X j) ≤ Y ∧ red (X j) = F j := by
  obtain ⟨B, b, e⟩ := exists_lat_le Y
  obtain ⟨X, m, x⟩ := exists_red_chain m (bot_le (a := B)) (by simpa [e])
  exact ⟨X, m, fun j => ⟨(lat_mono (x j).2.1).trans b, (x j).2.2⟩⟩

theorem exists_lift_antitone {J : Type*} [LinearOrder J] {F : J → K.Res.Sub ι} (m : Antitone F) (h : ∀ j, F j ≤ fib Y) :
    ∃ X : J → K.Sub ι, Antitone X ∧ ∀ j, lat (X j) ≤ Y ∧ red (X j) = F j :=
  let ⟨X, m, x⟩ := exists_lift_chain (J := Jᵒᵈ) m.dual_left fun _ => h _; ⟨fun j => X (OrderDual.toDual j), fun _ _ h => m h, fun _ => x _⟩

end RankTwoForms.ValuedField
