import Gln.GaussianModel.MaassForms.RichFields.Hall.BidiagonalBlock

noncomputable section
namespace SteinbergForms.Descent.Shadow
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Set Maass Hall

variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] {Θ : L.Sub (Unit ⊕ Unit)} {Λ : L.Sub (κ ⊕ Unit)}

def after (Λ : L.Sub (κ ⊕ Unit)) (Θ : L.Sub (Unit ⊕ Unit)) : L.Sub (κ ⊕ Unit) :=
  unpack (κ := Unit) (Λ.comap (.pull (Sum.map .inl id)) ⊓ Θ.comap (.pull (Sum.elim .inr (.inl ∘ .inr)))) ⊤

def nextMap (Λ : L.Sub (κ ⊕ Unit)) : L.Sub (Option κ ⊕ Unit) := Λ.comap (.pair (.pull (.inl ∘ some)) (.snd - .pull fun _ => .inl none))

def nextBlock (Λ : L.Sub (κ ⊕ Unit)) (H : L.Sub κ) (G : L.Sub Unit) : L.Sub (Option κ) := H.comap (.pull some) ⊓ unpack (nextMap Λ) G

theorem after_spec (h : IsMap Λ) (t : IsMap Θ) {Λ'} (eq : Λ' = after Λ Θ) : IsMap Λ' ∧
    ∀ {ι : Type} [Finite ι] (Y : L.Sub (ι × κ)), turn Θ (pack (packAlong ι Λ) Y) ≤ pack (packAlong ι Λ') Y := by
  obtain ⟨f, h⟩ := h; obtain ⟨g, t⟩ := t
  have e x : x ∈ Λ' ↔ x (.inr ()) = g fun _ => f fun i => x (.inl i) := by
    simp only [eq, after, mem_unpack, mem_inf, mem_comap, Mat.pull_app, h, t]
    exact ⟨fun ⟨y, _, a, b⟩ => b.trans (congrArg g (funext fun _ => a)), fun a => ⟨fun _ => f fun i => x (.inl i), trivial, rfl, a⟩⟩
  refine ⟨⟨fun x => g fun _ => f x, e⟩, fun Y y => ?_⟩
  simp only [mem_turn, mem_pack, mem_packAlong, e, h, t, Sum.elim_inl, Sum.elim_inr]
  exact fun ⟨x, ⟨z, m, a⟩, b⟩ => ⟨z, m, by simp [a, b]⟩

theorem block_spec [Tensor L] (h : IsMap Λ) {H : L.Sub κ} {G : L.Sub Unit} {Λ' H'} (eΛ : Λ' = nextMap Λ) (eH : H' = nextBlock Λ H G) :
    IsMap Λ' ∧ rk H' = rk H + rk G ∧ ∀ {ι : Type} [Finite ι] (K : L.Sub ι),
      rk (K.tens H') + exc (pack (packAlong ι Λ) (K.tens H)) (K ⊔ G.pow ι) ≤ rk (K.tens H) + rk (K ⊓ G.pow ι) ∧
        G.pow ι ⊓ (K ⊔ pack (packAlong ι Λ) (K.tens H)) ≤ pack (packAlong ι Λ') (K.tens H') := by
  obtain ⟨f, h⟩ := h
  have f0 : f (fun _ => 0) = 0 := ((h 0).1 (zero_mem _)).symm
  have e x : x ∈ Λ' ↔ x (.inr ()) = (f fun i => x (.inl (some i))) + x (.inl none) := by simp [eΛ, nextMap, h, sub_eq_iff_eq_add]
  have m x : x ∈ H' ↔ (fun i => x (some i)) ∈ H ∧ (fun _ => (f fun i => x (some i)) + x none) ∈ G := by
    simp only [eH, nextBlock, ← eΛ, mem_inf, mem_comap, Mat.pull_app, mem_unpack, e, Sum.elim_inl, Sum.elim_inr]
    exact and_congr_right fun _ => ⟨fun ⟨y, a, b⟩ => b ▸ a, fun a => ⟨_, a, rfl⟩⟩
  refine ⟨⟨fun x => (f fun i => x (some i)) + x none, e⟩, ?_⟩
  clear eΛ eH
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

end SteinbergForms.Descent.Shadow
