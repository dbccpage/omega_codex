import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Composites
import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Hulls Including

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {X Y : Sys Ω} {N A N' A' Q : Ω.Sub Unit} {ε δ η e : ℝ} {f : Ω.Map Unit Unit} {S : Set Site}
  {Δ : Ω.Sub (Unit ⊕ Unit)}

theorem excess_pos_of_dist (p : 0 < exc N A) (d : dist (N ⊓ A) (N ⊓ A') ≤ δ * exc N A) (l : δ < 1) : 0 < exc N A' := by
  nlinarith [(abs_le.1 (abs_excess_sub_le_dist₃ N A A')).1]

theorem Including.sys_inf (n : On S N) (a : On S A) (q : On Sᶜ Q) : sys (N ⊓ Q) A = sys N A * sys Q ⊥ := by
  rw [sys_mul n a q (Class.bot _), sup_bot_eq]

theorem Including.pos_of_le {a b c : ℝ} (z : 0 ≤ a) (p : 0 < b) (l : b ≤ c * a) : 0 < a := z.lt_of_ne (by rintro rfl; linarith)

variable [Complete Ω]

theorem Including.Maps.into (h : Maps k e N A N' A') (r : k.Rich) (p : 0 < exc N' A') (l : e ≤ ε * exc N A)
    (l' : e + exc N' A' ≤ (1 + ε) * exc N A) : Into k ε (sys N A) (sys N' A') := by
  have z := h.nonneg
  have p' := pos_of_le (exc_nonneg N A) (by positivity) l'
  obtain le | le := le_total (exc N' A') (exc N A)
  · have one := (div_le_one p').2 le
    obtain ⟨Q, q, -, eq⟩ := r.ample.exists_rk Set.countable_empty (by positivity) one
    rw [← into_mul_const_left q (Copying.rk_pos.1 (eq ▸ by positivity))]
    have g := ((Maps.of_le (e := 0) (A := ⊥) (A' := ⊥) (le_top (a := Q)) (by simp)).goes.mul_left (sys N' A') : Goes k ..)
    rw [← Sys.one_def, mul_one] at g
    refine ((h.goes.mul_right _).trans g).into ?_ ?_ <;> simp only [Sys.rank_mul, Sys.rank_sys, excess_bot₂, eq]
    · field_simp
    · rw [zero_mul, add_zero, ← mul_assoc]; gcongr
  · obtain ⟨Q, q, -, eq⟩ := r.ample.exists_rk Set.countable_empty (by positivity) ((div_le_one p).2 le)
    rw [← into_mul_const_right q (Copying.rk_pos.1 (eq ▸ by positivity))]
    have g := (Maps.const r k.top q (rk_mono le_top)).goes.mul_left (sys N' A')
    rw [← Sys.one_def, mul_one] at g
    rw [eq_div_iff p.ne'] at eq
    refine (h.goes.trans g).into ?_ ?_ <;> simp <;> linarith

theorem into_one (r : k.Rich) (x : 0 < X.rank) (y : 0 < Y.rank) : Into k 1 X Y := by
  obtain ⟨Q, q, -, e⟩ := r.ample.exists_rk Set.countable_empty y.le (Y.rank_le_size.trans Y.size_le_one)
  obtain ⟨Q', q', -, e'⟩ := r.ample.exists_rk Set.countable_empty x.le (X.rank_le_size.trans X.size_le_one)
  exact .of_mul_const (Goes.into ⟨_, _, _, _, Sys.sys_source _, Sys.sys_source _, .zero⟩ (by simp [e, e', mul_comm]) (one_mul _).ge)
    q (Copying.rk_pos.1 (e ▸ y)) q' (Copying.rk_pos.1 (e' ▸ x))

theorem into_of_map (r : k.Rich) (p : 0 < exc N' A') (c : k f.graph) (l : f.image N ≤ N') (d : dist (N ⊓ A) (N ⊓ f.preimage A') ≤ ε * exc N A)
    (e : exc N' A' ≤ (1 + δ) * exc N A) (z : 0 ≤ δ) : Into k (ε + δ) (sys N A) (sys N' A') :=
  Maps.into ⟨f, c, l, d⟩ r p (by linarith [mul_nonneg z (exc_nonneg N A)]) (by linarith)

theorem into_of_rel (r : k.Rich) (n' : k N') (p : 0 < exc N' A') (c : k Δ) (total : exc N (Δ.relPreimage N') ≤ η * exc N A)
    (inj : exc (N ⊓ Δ.relPreimage (N' ⊓ A')) A ≤ ε * exc N A) (e : exc N' A' ≤ (1 + δ) * exc N A) (z : 0 ≤ δ) :
    Into k (2 * (η + ε + δ)) (sys N A) (sys N' A') :=
  (Maps.of_rel r c n').into r p (by linarith [mul_nonneg z (exc_nonneg N A)]) (by linarith)

theorem into_of_rel_onto (r : k.Rich) (n' : k N') (p : 0 < exc N' A') (c : k Δ)
    (total : exc N (Δ.relPreimage N') ≤ ε * exc N A) (maps : exc (N' ⊓ Δ.relImage (N ⊓ A)) A' ≤ ε * exc N A)
    (onto : exc N' (N' ⊓ Δ.relImage N ⊔ A') ≤ ε * exc N A) (e : (1 - ε) * exc N A ≤ exc N' A') : Into k (12 * ε) (sys N A) (sys N' A') := by
  obtain ⟨f, h, m, rel⟩ := exists_section r c n'
  have l : f.image N ≤ N' := f.gc.l_le fun x _ => by simpa using m x
  set B := N' ⊓ Δ.relImage (N ⊓ A)
  have a : exc (N ⊓ A) (f.preimage B) ≤ exc N (Δ.relPreimage N') := by
    rw [← excess_self_inf₃ N (Δ.relPreimage N')]
    refine (excess_mono₃ le_rfl fun x h => ?_).trans (excess_inf_right_le _ _ A)
    exact Lin.Map.mem_preimage.2 ⟨m x, mem_relImage.2 ⟨x, ⟨h.1.1, h.2⟩, rel x h.1.2⟩⟩
  have b : N' ⊓ Δ.relImage N ≤ f.image N ⊔ B := fun y h => by
    obtain ⟨x, n, t⟩ := mem_relImage.1 h.2
    exact mem_sup.2 ⟨f x, Lin.Map.mem_image.2 ⟨x, n, rfl⟩, y - f x, ⟨sub_mem (H := N') h.1 (m x),
      mem_relImage.2 ⟨x - x, by simp, t.sub (rel x (mem_relPreimage.2 ⟨y, h.1, t⟩))⟩⟩, by simp⟩
  have u := (excess_mono₃ b (le_refl A')).trans (excess_sup_le₂ ..)
  rw [excess_image_eq_excess_preimage₄] at u
  rw [sup_comm, exc_sup_eq_sub_of_le inf_le_left] at onto
  have v := excess_triangle₄ (N ⊓ A) (f.preimage B) (f.preimage A')
  have w := f.excess_preimage_le₄ B A'
  have z := (exc_nonneg ..).trans total
  exact Maps.into ⟨f, h, l, ((dist_comm ..).trans (dist_kernel ..)).le⟩ r p (by linarith) (by linarith)

theorem into_of_isSub_near (r : k.Rich) (s : X.IsSub k Y) (e : Y.rank ≤ (1 + δ) * X.rank) : Into k δ X Y := by
  have le := s.rank_le
  obtain ⟨C, N, A, -, l, rfl, rfl⟩ := s
  have h : Maps k 0 C A N A := .of_le l (by simp)
  obtain eq | lt := le.eq_or_lt
  · exact h.goes.into eq (by linarith)
  simp only [Sys.rank_sys] at e lt
  exact h.into r ((exc_nonneg ..).trans_lt lt) (by linarith) (by linarith)

theorem into_of_incl (r : k.Rich) (h : Sys.Incl k ε X Y) (x : 0 < X.rank) : Into k (5 * ε) X Y := by
  obtain ⟨Q, N, A, N', A', q, z, e, rfl, l, d, s⟩ := h
  have p : 0 < (sys N A).rank := by simpa [e] using mul_pos x (Copying.rk_pos.2 z)
  rw [← into_mul_const_left q z, ← e]
  rw [sup_comm, exc_sup_eq_sub_of_le l] at s
  simp only [Sys.rank_sys] at p d s
  have ⟨a, b⟩ := abs_le.1 ((abs_excess_sub_le_dist₃ N A A').trans d)
  have p' := pos_of_le (c := 1 + ε) (exc_nonneg N' A') p (by linarith [excess_mono₃ l (le_refl A')])
  have z := nonneg_of_mul_nonneg_left (dist_nonneg.trans d) p'
  obtain big | small := le_total 1 (5 * ε)
  · exact (into_one r (by simpa) (by simpa)).mono big
  have : 3 * exc N' A' ≤ 5 * exc N A := by nlinarith
  exact (Maps.of_le l d).into r p' (by nlinarith) (by nlinarith)

theorem into_of_dist (r : k.Rich) (p : 0 < exc N A') (d : dist (N ⊓ A) (N ⊓ A') ≤ δ * exc N A) : Into k (2 * δ) (sys N A) (sys N A') :=
  (Maps.of_le le_rfl d).into r p (by linarith [dist_nonneg.trans d]) (by linarith [(abs_le.1 (abs_excess_sub_le_dist₃ N A A')).2])

theorem into_of_dist' (r : k.Rich) (p : 0 < exc N A') (d : dist (N ⊓ A) (N ⊓ A') ≤ δ * exc N A) : Into k (3 * δ) (sys N A') (sys N A) := by
  have ⟨a, b⟩ := abs_le.1 ((abs_excess_sub_le_dist₃ N A A').trans d)
  have p' := pos_of_le (c := 1 + δ) (exc_nonneg N A) p (by linarith)
  have z := nonneg_of_mul_nonneg_left (dist_nonneg.trans d) p'
  obtain big | small := le_total 1 (3 * δ)
  · exact (into_one r (by simpa) (by simpa)).mono big
  have : 2 * exc N A ≤ 3 * exc N A' := by nlinarith
  exact (Maps.of_le le_rfl ((dist_comm ..).trans_le d)).into r p' (by nlinarith) (by nlinarith)

theorem Into.move_right (h : Into k ε X (sys N A)) (r : k.Rich) (p : 0 < exc N A') (d : dist (N ⊓ A) (N ⊓ A') ≤ δ * exc N A) :
    Into k (ε + 2 * δ) X (sys N A') := h.trans (into_of_dist r p d)

theorem Into.move_left (h : Into k ε (sys N A) Y) (r : k.Rich) (p : 0 < exc N A') (d : dist (N ⊓ A) (N ⊓ A') ≤ δ * exc N A) :
    Into k (ε + 3 * δ) (sys N A') Y := add_comm ε _ ▸ (into_of_dist' r p d).trans h

theorem into_of_nearIso {J : Type} {A A' : J → Ω.Sub Unit} (r : k.Rich) (h : NearIso k δ N A N' A') (j : J) (l : A j ≤ N) (l' : A' j ≤ N')
    (p : 0 < exc N' (A' j)) (e : δ * rk N ≤ ε * exc N (A j)) : Into k (2 * ε) (sys N (A j)) (sys N' (A' j)) := by
  obtain ⟨S, c, ⟨n, a⟩, n', a'⟩ := Site.exists_large (((eventually_on N).and (eventually_on (A j))).and ((eventually_on N').and (eventually_on (A' j))))
  obtain ⟨Q, Q', Θ, q, q', t, o, o', z, z', iso, d⟩ := h S c
  rw [← into_mul_const_left q z, ← into_mul_const_right q' z', ← sys_inf n a o, ← sys_inf n' a' o']
  replace d : dist (A' j ⊓ Q') (Θ.relImage (A j ⊓ Q)) ≤ ε * exc (N ⊓ Q) (A j) := ((dist_comm ..).trans_le (d j)).trans (by
    rw [(On.indep_compl n o).rk_inf, excess_inf_eq_mul_rk₂ n a o]; linarith [mul_le_mul_of_nonneg_right e (rk_nonneg Q)])
  have le := inf_le_inf_right Q l
  have ker {N A Q : Ω.Sub Unit} (l : A ≤ N) : N ⊓ Q ⊓ A = A ⊓ Q := by order
  have u : exc (N' ⊓ Q') (A' j) - exc (N ⊓ Q) (A j) = rk (Θ.relImage (A j ⊓ Q)) - rk (A' j ⊓ Q') := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ker l, ker l', iso.rk_relImage, inf_eq_left.2 le, excess_bot₂]; linarith [iso.rk_sub, rk_bot (α := Ω.Sub Unit)]
  have v := excess_relPreimage_le Θ Θ (A' j ⊓ Q') (Θ.relImage (A j ⊓ Q))
  rw [iso.relPreimage_relImage, excess_self₃] at v
  replace v := (excess_mono₃ (inf_le_right (a := N ⊓ Q)) (show _ ≤ A j by order)).trans v
  have m := Maps.of_rel (N := N ⊓ Q) (A := A j) (A' := A' j) (N' := N' ⊓ Q') r t (iso.target ▸ k.map t)
  rw [ker l', ← relImage_relSymm _ (N' ⊓ Q'), iso.symm.relImage_source, excess_self₃] at m
  have w := dist_eq_two_mul_excess (A' j ⊓ Q') (Θ.relImage (A j ⊓ Q))
  exact m.into r (excess_inf_eq_mul_rk₂ n' a' o' ▸ mul_pos p (Copying.rk_pos.2 z')) (by linarith [dist_nonneg.trans d])
    (by linarith [(abs_le.1 ((abs_rk_sub_le ..).trans d)).1])

end SteinbergRankThree
