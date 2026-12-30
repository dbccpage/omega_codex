import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Displacement.Main

noncomputable section
namespace RankTwoForms.Algebraicity₂.Narrow
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Anchored Displacement HardSubspace₂ Equiv Filter

variable {K Ω : Lin} [Tensor K] [Tensor Ω] {α I : Type} [Fintype α] {N R : ℕ}

theorem le_displacement {Q : Partition Ω (Perm (Fin R))} {U} {S : Set Site} {P : Fin R → Set Site} {T : Fin R → Partition Ω α} {Θ : Fin R → Graph Ω}
    {X : Fin R → Fin R → α → Graph Ω} {d : ℝ} (q : Q.In (On S)) (u : On S U) (x : ∀ i j c, On S (X i j c)) (off : ∀ i, Disjoint (P i) S)
    (apart : Pairwise fun i i' => Disjoint (P i) (P i')) (t : ∀ i, (T i).In (On (P i))) (p : ∀ i, IsPacking (Θ i)) (o : ∀ i, On (P i) (Θ i))
    (h : ∀ c : Fin R → α, d ≤ displacement Q U fun i j => X i j (c i)) :
    d ≤ displacement Q U fun i j => turn (Θ i) ((T i).mix (X i j)) := by
  let θ (s : Finset (Fin R)) (c : Fin R → α) i j := if i ∈ s then turn (Θ i) ((T i).mix (X i j)) else X i j (c i)
  suffices ∀ s c, d ≤ displacement Q U (θ s c) by simpa [θ] using this .univ fun i => (T i).exists_ne_bot.choose
  intro s
  induction s using Finset.induction with
  | empty => simpa [θ] using h
  | insert k s n ih =>
    intro c
    have on c i j : On (P k)ᶜ (θ s c i j) := by
      unfold θ; split_ifs with m
      · have d := apart (ne_of_mem_of_not_mem m n).symm
        exact turn_mem _ (On.compl (o i) d) (((t i).subset d.subset_compl_left).mix fun _ => On.compl (x ..) (off k))
      · exact On.compl (x ..) (off k)
    have fix {ι : Type} [Finite ι] {Z : Ω.Sub ι} (z : On (P k)ᶜ Z) := Displacement.turn_of_indep (p k) (On.indep_compl (o k) z)
    have q π := On.compl (q π) (off k)
    have u := On.compl u (off k)
    obtain ⟨φ, e⟩ := exists_emb (p k)
    refine ((T k).le_mean fun a _ => ih (Function.update c k a)).trans_eq ?_
    rw [← displacement_mix (θ := fun a => θ s (Function.update c k a)) (fun π => (t k).off (q π)) ((t k).off u) fun _ _ _ => (t k).off (on ..),
      ← displacement_map φ (fun π => (e ..).trans (fix (q π))) ((e ..).trans (fix u))]
    congr 1; funext i j
    obtain rfl | ne := eq_or_ne i k
    · simp [θ, n, e]
    · have a a : θ s (Function.update c k a) i j = θ s c i j := by simp [θ, ne]
      simp only [a, e, (T k).mix_const ((t k).off (on c i j)), fix (on c i j)]
      simp [θ, ne]

theorem exists_still (𝓗 : HardSubspace K N) (e : SitedFieldEmbedding K Ω) {S : Set Site} {g : Fin 𝓗.R → Perm Site} {X : Fin 𝓗.R → Fin 𝓗.R → α → Graph Ω}
    {Y : Fin 𝓗.R → α → Graph Ω} (large : 2 ≤ N) (near : ∀ i, Near S (1 / 𝓗.L) (X i) Y) (card : Fintype.card α = 𝓗.m) (cS : S.Countable)
    (off : ∀ j, Disjoint 𝓗.S₀ (g j '' S)) (apart : Pairwise fun j j' => Disjoint (g j '' S) (g j' '' S))
    (x : ∀ i j c, IsChart (X i j c) ∧ On S (X i j c)) (y : ∀ j c, IsChart (Y j c) ∧ On S (Y j c)) :
    ∃ c : Fin 𝓗.R → α, (displacement (𝓗.Q.image e.toEmb) (e 𝓗.U) fun i j => perm (g j) (X i j (c i))) ≤ 𝓗.η := by
  choose T Θ u t p o near using near
  have : Nonempty (Fin 𝓗.R → α) := ⟨fun i => (T i).exists_ne_bot.choose⟩
  obtain ⟨a, h⟩ := Finite.exists_min fun c : Fin 𝓗.R → α => displacement (𝓗.Q.image e.toEmb) (e 𝓗.U) fun i j => perm (g j) (X i j (c i))
  have one : 1 ≤ N * Real.log 𝓗.L := by
    have : 2 * Real.log 2 ≤ N * Real.log 𝓗.L := by gcongr; exacts [mod_cast large, mod_cast 𝓗.two_le_b.trans 𝓗.b_le_L]
    linarith [Real.log_two_gt_d9]
  refine ⟨a, (le_mul_of_one_le_left dist_nonneg one).trans ?_⟩
  obtain ⟨P, cP, dP, t, o⟩ : ∃ P : Set Site, P.Countable ∧ Disjoint S P ∧ (∀ i, (T i).In (On P)) ∧ ∀ i, On P (Θ i) := by
    obtain ⟨P, l, c, t⟩ := On.exists_countable_family fun a : _ × α => t a.1 a.2
    obtain ⟨P', l', c', o⟩ := On.exists_countable_family o
    exact ⟨P ∪ P', c.union c', Set.subset_compl_iff_disjoint_left.1 (Set.union_subset l l'), fun i c => On.inl (t (i, c)), fun i => On.inr (o i)⟩
  obtain ⟨k, c, new⟩ := exists_copies (Fin 𝓗.R) cS cP (𝓗.countable.union (Set.countable_iUnion fun j => cS.image (g j))) dP
  have sub j : g j '' S ⊆ 𝓗.S₀ ∪ ⋃ j, g j '' S := fun s m => .inr (Set.mem_iUnion_of_mem j m)
  have S_P j i := (new i).mono_left (sub j)
  have x' i j c := On.image (x i j c).2 (g j)
  have t' i := (t i).copy (k i)
  have p' i := (p i).hom (perm (k i)).toHom
  have o' i := On.image (o i) (k i)
  refine (mul_le_mul_of_nonneg_left (le_displacement ((𝓗.Q_on.emb e).subset Set.subset_union_left) (On.inl (e.on 𝓗.U_on))
    (fun i j c => On.mono (x' i j c) (sub j)) (fun i => (new i).symm) c.pairwise t' p' o' h) (by linarith)).trans ?_
  refine still_graph 𝓗 e card off (fun i => (new i).mono_left Set.subset_union_left) apart c.pairwise S_P
    (fun i j => isChart_turn (p' i) (isChart_mix (fun c => (x i j c).1.map _) fun c => (t' i).off_of_disjoint (S_P j i) (x' ..)))
    (fun i j => turn_mem _ (On.inr (o' i)) (((t' i).subset Set.subset_union_right).mix fun _ => On.inl (x' ..))) t' (by simpa using u)
    (fun j c => (y j c).1.map (perm (g j)).toHom) (fun j c => On.image (y j c).2 (g j)) fun i j => ?_
  obtain ⟨f, fS, fP⟩ := Site.exists_glue₂ cS cP (g j) (k i) dP (S_P j i)
  have a : (T i).image (perm f) = (T i).image (perm (k i)) := Maass.Partition.ext fun c => On.congr (t i c) fP
  have := near i j
  rw [← (perm f).dist_eq, map_turn] at this
  simpa only [Partition.map_mix, a, On.congr (o i) fP, On.congr (x ..).2 fS, On.congr (y ..).2 fS] using this

def Thick (𝒰 : Ultrafilter I) (G : (α → I) → Prop) : Prop := ∀ A ∈ 𝒰, ∃ L, G L ∧ ∀ a, L a ∈ A

theorem exists_tuples (𝒰 : Ultrafilter I) (R : ℕ) : ∃ 𝒱 : Ultrafilter (Fin R → I), ∀ (α : Type) [Fintype α] (G : Fin R → (α → I) → Prop),
    (∀ i, Thick 𝒰 (G i)) → ∀ A ∈ 𝒱, ∃ L : Fin R → α → I, (∀ i, G i (L i)) ∧ ∀ c : Fin R → α, (fun i => L i (c i)) ∈ A := by
  induction R with
  | zero => exact ⟨pure default, fun α _ G _ A m => ⟨default, by simp, fun _ => by convert Ultrafilter.mem_pure.1 m⟩⟩
  | succ R h =>
    obtain ⟨𝒱, h⟩ := h
    refine ⟨𝒰.bind fun n => 𝒱.map (Fin.cons n ·), fun α _ G t A m => ?_⟩
    obtain ⟨L₀, g, l⟩ := t 0 {n : I | ∀ᶠ v : Fin R → I in 𝒱, Fin.cons (α := fun _ => I) n v ∈ A} m
    obtain ⟨L, g', l⟩ := h α _ (fun i => t i.succ) _ (eventually_all.2 l)
    refine ⟨Fin.cons L₀ L, Fin.cases g g', fun c => ?_⟩
    convert l (Fin.tail c) (c 0) using 1
    exact funext (Fin.cases rfl fun _ => rfl)

end RankTwoForms.Algebraicity₂.Narrow
