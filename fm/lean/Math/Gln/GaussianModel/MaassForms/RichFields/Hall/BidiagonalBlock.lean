import Gln.GaussianModel.MaassForms.RichFields.HallStatement
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace Maass.Hall
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Set
variable {L : Lin} [Tensor L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {S R : Set Site} {G U : L.Sub Unit} {X K Z : L.Sub ι}
  {Θ : L.Sub (Unit ⊕ Unit)} {k : SubField L}

theorem excess_pack_le {Ψ : L.Sub (ι ⊕ κ)} (X Y : L.Sub ι) : exc (pack Ψ X) (pack Ψ Y) ≤ exc X Y :=
  (excess_map_le₃ ..).trans ((excess_inf_inf ..).trans (by simpa using excess_comap_le₄ (.fst : Mat (ι ⊕ κ) ι) X Y))

theorem exists_emb (h : IsPacking Θ) : ∃ φ : Emb L L, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), turn Θ X = φ X :=
  let ⟨φ, e⟩ := Correction.exists_turn h; ⟨⟨φ, fun X => e X ▸ rk_turn h X⟩, e⟩

theorem exists_exchange (s : S.Countable) (r : R.Countable) : ∃ σ : Equiv.Perm Site, Disjoint (S ∪ R) (σ ⁻¹' S) ∧ ∀ x ∉ S ∪ σ ⁻¹' S, σ x = x := by
  have := s.to_subtype
  obtain ⟨u, i, n⟩ := Site.exists_new S (s.union r)
  let f : S ⊕ S ↪ Site := ⟨Sum.elim Subtype.val u, Subtype.val_injective.sumElim i fun a b e => n b (.inl (e ▸ a.2))⟩
  have a := Equiv.Perm.viaEmbedding_apply (Equiv.sumComm S S) f
  have b := Equiv.Perm.viaEmbedding_apply_of_notMem (Equiv.sumComm S S) f
  generalize Equiv.Perm.viaEmbedding (Equiv.sumComm S S) f = σ at a b
  have a₁ (x : S) : σ x = u x := a (.inl x)
  have a₂ (x : S) : σ (u x) = x := a (.inr x)
  refine ⟨σ, disjoint_right.2 fun x m => ?_, fun x m => b x ?_⟩
  · by_cases h : x ∈ range f
    · obtain ⟨y | y, rfl⟩ := h
      · exact (n y (.inl (a₁ y ▸ m))).elim
      · exact n y
    · exact (h ⟨.inl ⟨x, b x h ▸ m⟩, rfl⟩).elim
  · rintro ⟨y | y, rfl⟩
    · exact m (.inl y.2)
    · exact m (.inr (show σ (u y) ∈ S by simp [a₂]))

theorem excess_pack_packAlong_le {A B : L.Sub (μ ⊕ Unit)} {Y} (a : IsPacking A) (i : Indep X A) (j : Indep X B) (l : pack (packAlong ι A) Y ≤ X) :
    exc (pack (packAlong ι A) Y) (pack (packAlong ι B) Y) ≤ rk X * exc A B := by
  have e : pack (packAlong ι A) Y ⊓ ((A ⊓ B).map .snd).pow ι ≤ pack (packAlong ι B) Y := fun y ⟨m, n⟩ => by
    obtain ⟨x, h, m⟩ := mem_pack.1 m
    refine mem_pack.2 ⟨x, h, mem_packAlong.2 fun i => ?_⟩
    obtain ⟨z, -, p⟩ := mem_pack.1 (show (fun _ => y i) ∈ pack (A ⊓ B) ⊤ by simpa only [pack, comap_top, inf_top_eq] using mem_pow.1 n i)
    exact (a.packs.eq_iff p.1 (mem_packAlong.1 m i)).2 rfl ▸ p.2
  have f : 1 - rk ((A ⊓ B).map .snd) ≤ exc A B := by simpa [a.target, excess_eq_rank_sub_rank_inf₂] using excess_map_le₃ .snd A (A ⊓ B)
  grw [← e, excess_inf_le₂, excess_self₃, zero_add, l, exc_pow_eq_rk_mul_one_sub (by indep), f]; simp

theorem rk_step (i : Indep K U) (j : Indep G U) (l : Z ≤ U.pow ι) :
    rk (G.pow ι ⊓ (K ⊓ U.pow ι ⊔ Z)) = rk U * rk (K ⊓ G.pow ι) + exc Z K - exc Z (K ⊔ G.pow ι) := by
  have e (Y) : rk (Y ⊓ U.pow ι ⊔ Z) = rk (Y ⊓ U.pow ι) + exc Z Y := by
    have := rk_sup_add_inf (Y ⊓ U.pow ι) Z
    rw [inf_assoc, inf_eq_right.2 l, inf_comm Y Z] at this; rw [excess_eq_rank_sub_rank_inf₂]; linarith
  have a := rk_sup_add_inf (G.pow ι ⊓ U.pow ι) (K ⊓ U.pow ι ⊔ Z)
  rw [inf_assoc, inf_eq_right.2 (sup_le inf_le_right l), ← sup_assoc, ← sup_inf_pow (by indep) i, e, e, sup_comm _ K,
    rk_inf_pow (by indep), rk_inf_pow (by indep), rk_inf_pow i] at a
  linear_combination a - rk U * rk_sup_add_inf K (G.pow ι)

theorem le_mul_surplus [Complete L] (h : k.Rich) (s : S.Countable) (u : k U) (o : On Sᶜ U) (i : Indep K U) (z : On Sᶜ Z) (l : Z ≤ U.pow ι) (c : ℝ) :
    rk (K ⊓ Z) - c * rk Z ≤ rk U * surplus S c K := by
  obtain ⟨V, V', v, -, d, oK, oU⟩ := i.exists_countable
  obtain ⟨C, -, oC, e⟩ := h.exists_isCompl_off (le_baseConstantPart u) (s.union v) (compl_union .. ▸ On.inter o (On.compl oU d))
  have oX : On V (crowd S c K) := On.mono (crowd_on oK) sdiff_subset
  have oV : On Vᶜ C := On.mono oC (by simp)
  have add {A} (l : A ≤ U.pow ι) {B} (b : On V B) : rk (A ⊔ B ⊓ C.pow ι) = rk A + rk B * rk C := by
    rw [← rk_inf_pow (On.indep_compl b oV), ← rk_sup_add_inf, left_eq_add, rk_eq_zero, ← le_bot_iff]
    exact fun x m => funext fun i => congrFun (mem_bot.1 (e.disjoint.le_bot ⟨mem_pow.1 (l m.1) i, mem_pow.1 m.2.2 i⟩)) ()
  have a := le_surplus (Z := Z ⊔ crowd S c K ⊓ C.pow ι) (Class.sup _ z (Class.inf _ crowd_off (Class.pow _ (On.mono oC (by simp))))) c K
  have b : rk (K ⊓ Z ⊔ K ⊓ crowd S c K ⊓ C.pow ι) ≤ rk (K ⊓ (Z ⊔ crowd S c K ⊓ C.pow ι)) := rk_mono (inf_assoc K _ _ ▸ le_inf_sup)
  rw [add (inf_le_right.trans l) (Class.inf _ oK oX)] at b
  have q : rk U = 1 - rk C := by simpa [e.sup_eq_top, e.inf_eq_bot, rk_bot, eq_sub_iff_add_eq] using (rk_sup_add_inf U C).symm
  rw [add l oX] at a; rw [q]; unfold surplus at *; linarith

def IsMap (Λ : L.Sub (κ ⊕ Unit)) : Prop := ∃ f : (κ → L.M) → L.M, ∀ x, x ∈ Λ ↔ x (.inr ()) = f fun i => x (.inl i)

omit [Tensor L] in
theorem IsMap.comp {Λ : L.Sub (κ ⊕ Unit)} (h : IsMap Λ) (t : IsMap Θ) : ∃ Λ' : L.Sub (κ ⊕ Unit), IsMap Λ' ∧ (∀ P : Class L, P Λ → P Θ → P Λ') ∧
    ∀ {ι : Type} [Finite ι] (Y : L.Sub (ι × κ)), turn Θ (pack (packAlong ι Λ) Y) ≤ pack (packAlong ι Λ') Y := by
  obtain ⟨f, h⟩ := h; obtain ⟨g, t⟩ := t
  let Λ' : L.Sub (κ ⊕ Unit) := unpack (κ := Unit) (Λ.comap (.pull (Sum.map .inl id)) ⊓ Θ.comap (.pull (Sum.elim .inr (.inl ∘ .inr)))) ⊤
  have e x : x ∈ Λ' ↔ x (.inr ()) = g fun _ => f fun i => x (.inl i) := by
    simp only [Λ', mem_unpack, mem_inf, mem_comap, Mat.pull_app, h, t]
    exact ⟨fun ⟨y, _, a, b⟩ => b.trans (congrArg g (funext fun _ => a)), fun a => ⟨fun _ => f fun i => x (.inl i), trivial, rfl, a⟩⟩
  refine ⟨Λ', ⟨fun x => g fun _ => f x, e⟩, fun P _ _ => P.unpack (by in_class) P.top, fun Y y => ?_⟩
  simp only [mem_turn, mem_pack, mem_packAlong, e, h, t, Sum.elim_inl, Sum.elim_inr]
  exact fun ⟨x, ⟨z, m, a⟩, b⟩ => ⟨z, m, by simp [a, b]⟩

theorem isMap_of_packing (h : IsPacking Θ) : IsMap Θ := by
  choose f m using fun x => (h.auto.source x).2 (by simp)
  refine ⟨(f · ()), fun x => ⟨fun n => ?_, fun e => ?_⟩⟩
  · exact congrFun ((h.auto.eq_iff ((Sum.elim_comp_inl_inr x).symm ▸ n) (m _)).1 rfl) ()
  · convert m fun i => x (.inl i); ext (_ | _) <;> simp [e]

theorem IsMap.block {Λ : L.Sub (κ ⊕ Unit)} (h : IsMap Λ) (H : L.Sub κ) (G : L.Sub Unit) : ∃ (Λ' : L.Sub (Option κ ⊕ Unit)) (H' : L.Sub (Option κ)),
    IsMap Λ' ∧ (∀ P : Class L, P Λ → P H → P G → P Λ' ∧ P H') ∧ rk H' = rk H + rk G ∧ ∀ {ι : Type} [Finite ι] (K : L.Sub ι),
      rk (K.tens H') + exc (pack (packAlong ι Λ) (K.tens H)) (K ⊔ G.pow ι) ≤ rk (K.tens H) + rk (K ⊓ G.pow ι) ∧
        G.pow ι ⊓ (K ⊔ pack (packAlong ι Λ) (K.tens H)) ≤ pack (packAlong ι Λ') (K.tens H') := by
  obtain ⟨f, h⟩ := h
  have f0 : f (fun _ => 0) = 0 := ((h 0).1 (zero_mem _)).symm
  let Λ' : L.Sub (Option κ ⊕ Unit) := Λ.comap (.pair (.pull (.inl ∘ some)) (.snd - .pull fun _ => .inl none))
  have e x : x ∈ Λ' ↔ x (.inr ()) = (f fun i => x (.inl (some i))) + x (.inl none) := by simp [Λ', h, sub_eq_iff_eq_add]
  let H' := H.comap (.pull some) ⊓ unpack Λ' G
  have m x : x ∈ H' ↔ (fun i => x (some i)) ∈ H ∧ (fun _ => (f fun i => x (some i)) + x none) ∈ G := by
    simp only [H', mem_inf, mem_comap, Mat.pull_app, mem_unpack, e, Sum.elim_inl, Sum.elim_inr]
    exact and_congr_right fun _ => ⟨fun ⟨y, a, b⟩ => b ▸ a, fun a => ⟨_, a, rfl⟩⟩
  refine ⟨Λ', H', ⟨fun x => (f fun i => x (some i)) + x none, e⟩, fun P a b c => ⟨P.comap a, P.inf (P.comap b) (P.unpack (P.comap a) c)⟩, ?_⟩
  clear_value H' Λ'
  refine ⟨?_, fun {ι} _ K => ⟨?_, fun y ⟨g, s⟩ => ?_⟩⟩
  · let j : Mat Unit (Option κ) := .of (fun x o => o.elim (x ()) fun _ => 0) fun _ _ o => by cases o <;> simp
    rw [← rk_exact (.pull some) H', add_comm, ← rk_map_eq (f := j) (X := G) fun x _ z => funext fun _ => by simpa [j] using congrFun z none]
    congr 2 <;> ext x <;> simp only [Lin.Sub.mem_map, mem_inf, mem_comap, Mat.pull_app, m, mem_bot]
    · exact ⟨fun ⟨_, a, b⟩ => b ▸ a.1, fun a => ⟨fun o => o.elim (-f x) x, ⟨a, by simp⟩, rfl⟩⟩
    · refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨y, a, b⟩ => by simpa [← b, j, f0, Pi.zero_def] using a⟩
      simp only [funext_iff, Pi.zero_apply] at b
      exact ⟨fun _ => x none, by simpa [b, f0] using a, by ext (_ | _) <;> simp [j, b]⟩
  · let p : Mat (ι × Option κ) (ι × κ) := .pull fun a => (a.1, some a.2)
    let j : Mat ι (ι × Option κ) := .of (fun x a => a.2.elim (x a.1) fun _ => 0) fun _ _ ⟨_, o⟩ => by cases o <;> simp
    have a : K.tens H' ⊓ ker p ≤ (K ⊓ G.pow ι).map j := fun x ⟨a, b⟩ => by
      replace b i k : x (i, some k) = 0 := by simpa [p] using congrFun (mem_bot.1 (mem_comap.1 b)) (i, k)
      replace a := mem_tens.1 a
      exact ⟨fun i => x (i, none), ⟨a.1 _, mem_pow.2 (by simpa [m, b, f0] using a.2)⟩, by ext ⟨_, _ | _⟩ <;> simp [j, b]⟩
    have b : (K.tens H').map p ≤ K.tens H := map_le_iff.2 fun x => by simp +contextual [p, m]
    have c : pack (packAlong ι Λ) ((K.tens H').map p) ≤ K ⊔ G.pow ι := fun y n => by
      obtain ⟨_, ⟨x, a, rfl⟩, b⟩ := mem_pack.1 n
      replace a := mem_tens.1 a
      simp [mem_packAlong, h, p] at b
      exact mem_sup.2 ⟨_, neg_mem (a.1 none), _, mem_pow.2 fun i => ((m _).1 (a.2 i)).2, by ext; simp [b]⟩
    have d := excess_pack_le (Ψ := packAlong ι Λ) (K.tens H) ((K.tens H').map p)
    rw [excess_of_ge₂ b] at d; grw [← c]
    linarith [rk_exact p (K.tens H'), rk_mono a, rk_map_le j (K ⊓ G.pow ι)]
  · obtain ⟨w, k, u, n, rfl⟩ := mem_sup.1 s
    obtain ⟨x, a, b⟩ := mem_pack.1 n
    replace a := mem_tens.1 a
    simp [mem_packAlong, h] at b
    refine mem_pack.2 ⟨fun a => a.2.elim (w a.1) fun j => x (a.1, j), mem_tens.2 ⟨Option.forall.2 ⟨k, a.1⟩, fun i => ?_⟩, ?_⟩
    · simpa [m, a.2, b, add_comm] using mem_pow.1 g i
    · simp [mem_packAlong, e, b, add_comm]

end Maass.Hall
