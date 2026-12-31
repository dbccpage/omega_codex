import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Pullback.FreeModule

namespace SteinbergRankThree.Picard.Graded
open GaussianFoundations Finset

variable {κ S : Type} [CommRing S] {sec : (κ → ℕ) → AddSubgroup S} {D a d : κ → ℕ} {n : ℕ} {s : Fin n → S} (E : Graded sec D)
  {f : Finset (Fin n) × Unit → E.L.M}

private theorem mem_closed : f ∈ chains a d n E.top ⊓ (E.koszul a d s).preimage (chains a d n E.bot) ↔
    (∀ I, (fun i => f (I, i)) ∈ E.top (a + #I • d)) ∧ ∀ I, E.diff a d s (fun I i => f (I, i)) I ∈ E.bot (a + #I • d) := by
  simp only [Lin.Sub.mem_inf, chains, Lin.Map.mem_preimage, Lin.Sub.mem_pi, koszul_apply]

private theorem mem_exact : f ∈ (E.koszul a d s).image (chains a d n E.top) ⊔ chains a d n E.bot ↔ ∃ g : Finset (Fin n) → Unit → E.L.M,
    (∀ I, g I ∈ E.top (a + #I • d)) ∧ ∀ I, (fun i => f (I, i)) - E.diff a d s g I ∈ E.bot (a + #I • d) := by
  simp only [Lin.Sub.mem_sup, ← eq_sub_iff_add_eq', exists_eq_right, Lin.Map.mem_image, exists_exists_and_eq_and]
  simp only [chains, Lin.Sub.mem_pi, koszul_apply]
  exact ⟨fun ⟨g, h⟩ => ⟨_, h⟩, fun ⟨g, h⟩ => ⟨Function.uncurry g, h⟩⟩

end SteinbergRankThree.Picard.Graded

namespace SteinbergRankThree.Picard.Slices.Nets.Cover
open GaussianFoundations Finset MvPolynomial Picard.Graded

variable {κ S : Type} [DecidableEq κ] [CommRing S] {N : Nets κ S} {X : N.Cover} {D a : κ → ℕ} {E : Graded N.sec D} {k l d : X.ι → ℕ}
  {μ : X.ι × Fin 2 →₀ ℕ} {i : X.ι} {x y z : Unit → X.Mon D → E.L.M}

theorem coef_pencil (r : k + Pi.single i 1 = l) (w : l ≤ D ∘ X.π) (m : x ∈ X.spread D E.top k) (c μ) :
    X.coef μ (X.times E k l (X.pencil i c) x) = if .single (i, c) 1 ≤ μ then X.coef (μ - .single (i, c) 1) x else 0 :=
  coef_times_monomial (by simpa) w m μ

theorem pencil_inj (r : k + Pi.single i 1 = l) (w : l ≤ D ∘ X.π) (m : x ∈ X.spread D E.top k)
    (h : X.times E k l (X.pencil i 0) x ∈ X.spread D E.bot l) : x ∈ X.spread D E.bot k := mem_spread.2 fun μ => by
  have h := mem_spread.1 h (μ + .single (i, 0) 1)
  rwa [coef_pencil r w m, ite_eq_left le_add_self, add_tsub_cancel_right, slot_add (k := k) (by simpa)] at h

theorem pencil_mid {l'} (r : k + Pi.single i 1 = l) (r' : l + Pi.single i 1 = l') (w' : l' ≤ D ∘ X.π) (m : y ∈ X.spread D E.top l)
    (n : z ∈ X.spread D E.top l) (h : X.times E l l' (X.pencil i 0) z - X.times E l l' (X.pencil i 1) y ∈ X.spread D E.bot l') :
    ∃ x ∈ X.spread D E.top k, y - X.times E k l (X.pencil i 0) x ∈ X.spread D E.bot l := by
  have w := le_self_add.trans (r'.trans_le w')
  obtain ⟨x, t, e⟩ := exists_coef (Z := E.top) (le_self_add.trans (r.trans_le w)) (f := fun μ => X.coef (μ + .single (i, 0) 1) y) fun μ => by
    rw [← slot_add (l := l) (ν := .single (i, 0) 1) (by simpa)]; exact mem_spread.1 m _
  refine ⟨x, t, mem_spread.2 fun μ => ?_⟩
  rw [map_sub, coef_pencil r w t, e]
  split_ifs with u
  · rw [tsub_add_cancel_of_le u, sub_self]; exact zero_mem _
  · have h := mem_spread.1 h (μ + .single (i, 1) 1)
    rw [sub_zero]
    rwa [map_sub, coef_pencil r' w' m, ite_eq_left le_add_self, add_tsub_cancel_right, slot_add (k := l) (by simpa),
      coef_pencil r' w' n, ite_eq_right (by simpa using u), zero_sub, neg_mem_iff] at h

theorem coef_form {f} (F : IsForm d f) (r : k + d = l) (w : l ≤ D ∘ X.π) (m : x ∈ X.spread D E.top k) (h : pencilDegree μ i < d i) :
    X.coef μ (X.times E k l (f.map (Int.castRingHom S)) x) = 0 := by
  obtain ⟨s, t, e⟩ : ∃ s : _ → S, (∀ ν, s ν ∈ N.sec 0) ∧ f.map (Int.castRingHom S) = ∑ ν ∈ f.support, monomial ν (s ν) := by
    refine ⟨fun ν => Int.castRingHom S (f.coeff ν), fun ν => by simpa using zsmul_mem N.one_mem (f.coeff ν), ?_⟩
    simp only [← map_monomial, ← map_sum, ← f.as_sum]
  have u {ν s} (h : ν ∈ f.support) : s ∈ N.sec 0 → monomial ν s ∈ X.sec d := X.monomial_mem (a := 0) (by simp [F ν h])
  have v := act_sum (E := X.free E) (I := f.support) (t := fun ν => monomial ν (s ν)) r w (fun ν h => u h (t ν)) m
  dsimp only at v
  rw [e, v, map_sum]
  refine sum_eq_zero fun ν n => ?_
  have c : C (s ν) ∈ X.sec 0 := X.C_mem (a := 0) (t ν)
  rw [← mul_one (s ν), ← C_mul_monomial, mul_comm, times_mul (add_zero k) r w (u n N.one_mem) c m,
    coef_times_monomial (by rwa [F ν n]) w (times_mem E.whole (add_zero k) (le_self_add.trans (r.trans_le w)) c m)]
  exact ite_eq_right fun l => h.not_ge (F ν n ▸ add_le_add (l _) (l _))

theorem coef_w {c} (r : k + Pi.single (X.π i) 1 ∘ X.π = l) (w : l ≤ D ∘ X.π) (m : x ∈ X.spread D E.top k) (p : a ∘ X.π + pencilDegree μ = k)
    (h : pencilDegree μ i = 0) :
    X.coef μ (X.times E k l (X.w (X.place (X.π i) c)) x) = E.act a (a + Pi.single (X.π i) 1) (N.x _ c) (X.coef μ x) := by
  have F := X.z_form (X.place _ c)
  rw [line_place] at F
  rw [Cover.w, y_place]
  refine (congrArg (X.coef μ) (act_sub (E := X.free E) r w (X.C_mem (N.x_mem _ c)) (X.form_mem F) m)).trans ?_
  dsimp only
  rw [map_sub, coef_form (i := i) F r w m (by simp [h]), sub_zero, coef_times_C r w m, rest_eq p]

variable (X E) in
noncomputable abbrev atPencil (i : X.ι) : (X.free E).Sub := (X.free E).multiples univ (X.pencil_mem i)

theorem mem_atPencil (w : k ≤ D ∘ X.π) (m : x ∈ X.spread D E.top k) :
    x ∈ (X.atPencil E i).obj k ↔ ∀ a μ, a ∘ X.π + pencilDegree μ = k → pencilDegree μ i = 0 → X.coef μ x ∈ E.bot a := by
  refine ⟨fun h a μ p z => multiples_induction h ((E.bot a).group.comap (X.coef μ)) (fun x m => ?_) fun c _ l r x m => ?_, fun h => ?_⟩
  · have := mem_spread.1 m μ; rwa [slot_eq p] at this
  · show X.coef μ (X.times E l k _ x) ∈ E.bot a
    rw [coef_pencil r w m, ite_eq_right (by unfold pencilDegree at z; fin_cases c <;> simp <;> omega)]; exact zero_mem _
  rw [← sum_term x]
  refine sum_mem fun ⟨μ, _⟩ _ => ?_
  have m := mem_spread.1 m μ
  by_cases p : ∃ a : κ → ℕ, a ∘ X.π + pencilDegree μ = k
  swap; · rw [slot_eq_bot p, Lin.Sub.mem_bot] at m; simp only [m, map_zero]; exact zero_mem _
  obtain ⟨a, p⟩ := p
  rw [slot_eq p] at m
  by_cases z : ∃ c, Finsupp.single (i, c) 1 ≤ μ
  · obtain ⟨c, z⟩ := z
    obtain ⟨ν, rfl⟩ := le_iff_exists_add'.1 z
    have r : a ∘ X.π + pencilDegree ν + Pi.single i 1 = k := by simpa [add_assoc] using p
    have t := times_term (s := 1) (e := 0) (ν := .single (i, c) 1) rfl (by simp) r w m
    rw [add_zero, E.act_one (le_window p w).1 m] at t
    exact t ▸ act_mem_multiples (E := X.free E) (h := X.pencil_mem i) (mem_univ c) r w (term_mem rfl (le_self_add.trans (r.trans_le w)) m)
  · exact (X.atPencil E i).bot_le k (term_mem p w (h a μ p (by simpa [pencilDegree] using z)))

theorem degree_step (p : a ∘ X.π + pencilDegree μ = k) (t : ℕ) (e : κ → ℕ) : (a + t • e) ∘ X.π + pencilDegree μ = k + t • e ∘ X.π := by
  rw [← p, add_right_comm]; rfl

theorem mem_atPencil_add {t : ℕ} (w : k + t • Pi.single (X.π i) 1 ∘ X.π ≤ D ∘ X.π) (m : x ∈ X.spread D E.top (k + t • Pi.single (X.π i) 1 ∘ X.π)) :
    x ∈ (X.atPencil E i).obj (k + t • Pi.single (X.π i) 1 ∘ X.π) ↔
      ∀ a μ, a ∘ X.π + pencilDegree μ = k → pencilDegree μ i = 0 → X.coef μ x ∈ E.bot (a + t • Pi.single (X.π i) 1) := by
  refine (mem_atPencil w m).trans ⟨fun h a μ p => h _ μ (degree_step p ..), fun h a μ p z => ?_⟩
  have l : t • Pi.single (X.π i) 1 ≤ a := fun j => by
    have : a (X.π i) = k i + t := by simpa [z] using congrFun p i
    by_cases e : j = X.π i <;> simp [e, this]
  obtain ⟨a, rfl⟩ := le_iff_exists_add'.1 l
  exact h a μ (add_right_cancel ((degree_step rfl ..).symm.trans p)) z

variable (X E) in
noncomputable abbrev fibre (i : X.ι) := (X.free E).modulo (X.atPencil E i)

section
variable {f : Finset (Fin (N.n (X.π i))) → Unit → X.Mon D → E.L.M} (w : k + N.n (X.π i) • Pi.single (X.π i) 1 ∘ X.π ≤ D ∘ X.π)
  (m : ∀ I, f I ∈ X.spread D E.top (k + #I • Pi.single (X.π i) 1 ∘ X.π))
include w m

theorem diff_mem_spread (I) : (X.fibre E i).diff k (Pi.single (X.π i) 1 ∘ X.π) (fun c => X.w (X.place _ c)) f I ∈
    X.spread D E.top (k + #I • Pi.single (X.π i) 1 ∘ X.π) :=
  diff_mem (fun c => by simpa only [Cover.d, line_place] using X.w_mem (X.place _ c)) w (X.fibre E i).whole fun _ _ => m _

theorem coef_diff (p : a ∘ X.π + pencilDegree μ = k) (z : pencilDegree μ i = 0) (I) :
    X.coef (L := E.L) μ ((X.fibre E i).diff k (Pi.single (X.π i) 1 ∘ X.π) (fun c => X.w (X.place _ c)) f I) =
      E.diff a (Pi.single (X.π i) 1) (N.x _) (fun I => X.coef μ (f I)) I := by
  simp only [diff, map_sum, map_zsmul]
  refine sum_congr rfl fun c u => ?_
  rw [coef_w (degree_erase u) (degree_le w I) (m _) (degree_step p _ (Pi.single (X.π i) 1)) z, degree_erase u]

end

theorem exact_fibre {ε} (o : 0 ≤ ε) (h : E.Regular N.x ε) (i) :
    (X.fibre E i).Exact (Pi.single (X.π i) 1 ∘ X.π) (fun c => X.w (X.place (X.π i) c)) ε := fun k w => by
  let G (μ : X.Mon D) := X.rest k μ.1 ∘ X.π + pencilDegree μ.1 = k ∧ pencilDegree μ.1 i = 0
  have s {μ} (g : G μ) (t) := degree_step g.1 t (Pi.single (X.π i) 1)
  have h (μ) (g : G μ) := h _ _ (le_window (s g _) w).1
  unfold defect at h ⊢
  refine Power.excess_le_of_coordinates o h (fun f m μ g => ?_) fun f m b => ?_ <;> rw [(X.fibre E i).mem_closed] at m
  · rw [E.mem_closed]
    refine ⟨fun I => ?_, fun I => ?_⟩
    · have := Power.mem_sum.1 (m.1 I) μ; rwa [slot_eq (s g #I)] at this
    · have z := (mem_atPencil_add (degree_le w I) (diff_mem_spread w m.1 I)).1 (m.2 I) _ _ g.1 g.2
      rw [coef_diff w m.1 g.1 g.2] at z
      simpa only [coef_val] using z
  simp only [E.mem_exact] at b
  choose! g t b using b
  have t (I : Finset (Fin (N.n (X.π i)))) : (fun u μ => if G μ then g μ I u else 0) ∈ X.spread D E.top (k + #I • Pi.single (X.π i) 1 ∘ X.π) :=
    Power.mem_sum.2 fun μ => by
      by_cases g : G μ
      · simpa only [ite_eq_left g, slot_eq (s g #I)] using t μ g I
      · simp only [ite_eq_right g]; exact zero_mem _
  rw [(X.fibre E i).mem_exact]
  refine ⟨_, t, fun I => (mem_atPencil_add (degree_le w I) (sub_mem (m.1 I) (diff_mem_spread w t I))).2 fun a μ p z => ?_⟩
  obtain ⟨μ, rfl⟩ : ∃ ν : X.Mon D, ν.1 = μ := ⟨⟨μ, (le_window p (le_self_add.trans w)).2⟩, rfl⟩
  obtain rfl := rest_eq p
  rw [map_sub, coef_diff w t p z]
  simpa only [coef_val, ite_eq_left (c := G μ) ⟨p, z⟩] using b μ ⟨p, z⟩ I

end SteinbergRankThree.Picard.Slices.Nets.Cover
