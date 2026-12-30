import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.GradedPrimes
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.LimitOperators
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.HilbertPolynomial

namespace SteinbergRankThree.Picard.Cox
open Filter MvPolynomial Local

variable {Λ S Ω : Type} [AddCommMonoid Λ] [CommRing S] {C : Cox Λ S}

variable (C) in
def Counts (Z : (C.Net →₀ ℕ) → S → Prop) (I : Ideal (MvPolynomial C.Net ℝ)) : Prop := ∀ {n} (d : Fin n → C.Net →₀ ℤ),
  (∀ (Rel : ∀ {n}, (Fin n → C.Net →₀ ℤ) → Prop) (A : Type) [CommRing A], C.Operators Z @Rel A → Rel d) → ∏ i, along (d i) ∈ I

theorem Counts.mem {Z I} (k : C.Counts Z I) (h : C.IsPoint Z) {J} (p : h.point ∈ C.zeros J) {g}
    (m : rename Net.line g ∈ C.relations (C.zeros J)) : g ∈ I := by
  obtain ⟨z, w, e⟩ := C.exists_net_add
  let α (j : C.Net) := Ideal.Quotient.mk I (X j)
  have single (j : C.Net) : along (.single j 1) = X j := by simp [along]
  have lin (x : C.Net) d (q : C.line d = z.line + x.line) : Ideal.Quotient.mk I (along (toInt d)) = α z + α x := by
    have := k _ fun _ _ _ O => O.rel h z (fun _ : Fin 1 => x) (fun _ => q) (fun _ => x.mem) (fun _ _ _ => by simp [mul_comm])
      fun q _ => ⟨0, q.net x.isNet⟩
    simpa [← Ideal.Quotient.eq_zero_iff_mem, single, sub_sub, sub_eq_zero] using this
  have same d d' (q : C.line d = C.line d') : Ideal.Quotient.mk I (along (toInt d)) = Ideal.Quotient.mk I (along (toInt d')) := by
    simpa using (lin (w (C.line d)) (.single z 1 + (.single z 1 + d)) (by simp [e])).trans
      (lin _ (.single z 1 + (.single z 1 + d')) (by simp [e, q])).symm
  let β μ := α (w μ) - α z
  have net (j : C.Net) : β j.line = α j := by
    simpa [β, single, sub_eq_iff_eq_add'] using lin j (.single (w j.line) 1) (by simp [e])
  have le : C.relations (C.zeros J) ≤ RingHom.ker (aeval (R := ℝ) β) := by
    refine Ideal.span_le.2 ?_
    rintro _ (⟨μ, ν, rfl⟩ | ⟨ι, _, a, b, ⟨n, x, y, nets, my, ap⟩, rfl⟩)
    · have : α (w (μ + ν)) + α z = α (w μ) + α (w ν) := by
        simpa [single] using same (.single (w (μ + ν)) 1 + .single z 1) (.single (w μ) 1 + .single (w ν) 1) (by simp [e]; abel)
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, β]
      linear_combination this
    · let f := (Fintype.equivFin ι).symm
      have := k _ fun _ _ _ O => O.rel h z (fun i => ⟨_, _, _, nets (f i)⟩) (a := fun i => a (f i)) (d := fun i => .single (w (a (f i))) 1)
        (by simp [e]) (fun i => my (f i)) (fun i => (ap _ p).1 (f i)) fun q l => f.surjective.exists.1 (ap q fun s m => l _ (p s m)).2
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_prod] at this
      rw [SetLike.mem_coe, RingHom.mem_ker, ← this, map_prod, ← f.prod_comp]
      exact Finset.prod_congr rfl fun i _ => by simp only [map_sub, aeval_X, net ⟨_, _, _, nets (f i)⟩]; simp [single, β, α]
  have eq : aeval (R := ℝ) (β ∘ Net.line) = Ideal.Quotient.mkₐ ℝ I := algHom_ext fun j => by simpa using net j
  simpa [aeval_rename, eq, Ideal.Quotient.eq_zero_iff_mem] using le m

theorem mem_sec_of_subset {F : Finset C.Net} {d : C.Net →₀ ℕ} {s} (l : d.support ⊆ F) (m : s ∈ C.sec (C.line d)) :
    s ∈ C.sec (∑ j : F, d j • j.1.line) := by
  rwa [line, Finsupp.linearCombination_apply, d.sum_of_support_subset l _ (by simp), ← Finset.sum_coe_sort] at m

theorem Slice.Kills.sub {Y : C.Slice} {d : C.Net →₀ ℕ} {s t} (h : Y.Kills d s) (k : Y.Kills d t) (l : d.support ⊆ Y.F)
    (ms : s ∈ C.sec (C.line d)) (mt : t ∈ C.sec (C.line d)) : Y.Kills d (s - t) := fun a la x m => by
  have := Y.E.act_add rfl la (mem_sec_of_subset l (sub_mem ms mt)) (mem_sec_of_subset l mt) m
  rw [← sub_eq_of_eq_add this, sub_add_cancel]
  exact sub_mem (h a la x m) (k a la x m)

theorem Slice.Kills.mul {Y : C.Slice} {d e : C.Net →₀ ℕ} {s t} (h : Y.Kills d s) (l : d.support ⊆ Y.F) (l' : e.support ⊆ Y.F)
    (ms : s ∈ C.sec (C.line d)) (mt : t ∈ C.sec (C.line e)) : Y.Kills (d + e) (s * t) := fun a la x m => by
  have q : (a + fun j : Y.F => d j) + (fun j : Y.F => e j) = a + fun j : Y.F => (d + e) j := add_assoc ..
  rw [mul_comm, Y.E.act_mul rfl q la (mem_sec_of_subset l' mt) (mem_sec_of_subset l ms) m]
  exact Y.E.act_bot q la (mem_sec_of_subset l' mt) (h a (le_self_add.trans (q.trans_le la)) x m)

variable (C) in
structure Fine (U : Ultrafilter Ω) (Y : Ω → C.Slice) (N : Ω → ℕ) : Prop where
  mem (j) : ∀ᶠ ω in U, j ∈ (Y ω).F
  large (k) : ∀ᶠ ω in U, k ≤ N ω
  wide (ω j) : 2 * N ω + j.1.n ≤ (Y ω).D j
  prime {d e s t} : s ∈ C.sec (C.line d) → t ∈ C.sec (C.line e) → ∀ᶠ ω in U, (Y ω).Kills (d + e) (s * t) → (Y ω).Kills d s ∨ (Y ω).Kills e t

def annLim {σ : Type} (U : Filter Ω) (Q : Ω → MvPolynomial σ ℝ) : Ideal (MvPolynomial σ ℝ) where
  carrier := {g | ∀ᶠ ω in U, g ∈ ann (Q ω)}
  zero_mem' := by simp
  add_mem' a b := (Eventually.and a b).mono fun _ h => add_mem h.1 h.2
  smul_mem' c _ a := Eventually.mono a fun _ => Ideal.mul_mem_left _ c

namespace Fine

variable {U : Ultrafilter Ω} {Y : Ω → C.Slice} {N : Ω → ℕ} (h : C.Fine U Y N) {Q : Ω → MvPolynomial C.Net ℝ} (poly : ∀ ω, (Y ω).IsPoly (Q ω))
include h

theorem subset (F : Finset C.Net) : ∀ᶠ ω in U, F ⊆ (Y ω).F := (eventually_all_finset F).2 fun j _ => h.mem j

include poly

theorem counts : C.Counts (fun d s => ∀ᶠ ω in U, (Y ω).Kills d s) (annLim U Q) := fun {n} d k => by
  let box ω (a : C.Net → ℤ) := ∀ j, N ω ≤ a j ∧ a j ≤ N ω + (Q ω).degreeOf j
  let P ω (a : C.Net → ℤ) := ∑ I : Finset (Fin n), (-1) ^ I.card * eval (fun j => ((a + ⇑(∑ i ∈ I, d i)) j : ℝ)) (Q ω) = 0
  have worst ω : ∃ o, box ω o ∧ (P ω o → ∀ a, box ω a → P ω a) := by
    by_cases! all : ∀ a, box ω a → P ω a
    · exact ⟨fun _ => N ω, fun j => by simp, fun _ => all⟩
    · exact all.imp fun a k => ⟨k.1, fun p => (k.2 p).elim⟩
  choose o b all using worst
  have deep (a : C.Net →₀ ℤ) : ∀ᶠ ω in U, (Y ω).Inside (o ω + a) := by
    filter_upwards [(eventually_all_finset a.support).2 fun j _ => h.large (a j).natAbs] with ω l j
    have := b ω j
    have := h.wide ω j
    have := ((poly ω).degree j).trans_eq (ite_eq_left j.2)
    have := fun n => l j (Finsupp.mem_support_iff.2 n)
    rw [Pi.add_apply]
    omega
  obtain ⟨A, _, ⟨O⟩⟩ := exists_operators U Y o h.mem deep
  filter_upwards [k _ A O, eventually_all.2 fun I : Finset (Fin n) => deep (∑ i ∈ I, d i)] with ω e i
  exact prod_mem_ann d (fun _ => N ω) (all ω (by simpa only [P, (poly ω).rank _ (i _)] using e))

theorem isPoint (ne : 1 ∉ annLim U Q) : C.IsPoint fun d s => ∀ᶠ ω in U, (Y ω).Kills d s where
  sub {d _ _} ms mt a b := by filter_upwards [a, b, h.subset d.support] with ω a b l using a.sub b l ms mt
  mul {d e s t} ms mt := by
    rw [← Ultrafilter.eventually_or]
    refine eventually_congr ?_
    filter_upwards [h.prime ms mt, h.subset d.support, h.subset e.support] with ω p l l'
    exact ⟨p, fun k => k.elim (·.mul l l' ms mt) fun k => by rw [add_comm, mul_comm]; exact k.mul l' l mt ms⟩
  ϖ := .of_forall fun ω => (Y ω).kills
  net j := by
    refine not_forall.1 fun k => ne (h.counts poly (n := 0) 0 fun _ A _ O => O.count (φ := 0) finZeroElim fun 𝔭 _ _ => ⟨j, fun c => ?_⟩)
    simp [O.zero (j.mem_line c) (k c)]

end Fine

theorem exists_stage {B : Set (MvPolynomial C.Net ℝ)} (ne : B.Nonempty)
    (h : ∀ p, ∃ J, p ∈ C.zeros J ∧ ∃ g ∈ B, rename Net.line g ∈ C.relations (C.zeros J)) :
    ∀ᶠ F : Finset C.Net in atTop, ∃ (T : Finset ((F → ℕ) × S)) (N : ℕ), (∀ t ∈ T, t.2 ∈ C.sec (∑ j, t.1 j • j.1.line)) ∧
      ∀ D E regular kills, (∀ j, N ≤ D j) → Graded.IsPrime E T 2 →
        ∃ Q, (Slice.mk F D E regular kills).IsPoly Q ∧ ∃ g ∈ B, g ∈ Local.ann Q := by
  classical
  by_contra bad
  rw [not_eventually, frequently_atTop] at bad
  let Sec := {t : (C.Net →₀ ℕ) × S // t.2 ∈ C.sec (C.line t.1)}
  have ex (ω : Finset C.Net × Finset Sec × ℕ) : ∃ (Y : C.Slice) (Q : _), Y.IsPoly Q ∧ (∀ g ∈ B, g ∉ ann Q) ∧ ω.1 ⊆ Y.F ∧
      (∀ j, 2 * ω.2.2 + j.1.n ≤ Y.D j) ∧
        ∀ s ∈ ω.2.1, ∀ t ∈ ω.2.1, Y.Kills (s.1.1 + t.1.1) (s.1.2 * t.1.2) → Y.Kills s.1.1 s.1.2 ∨ Y.Kills t.1.1 t.1.2 := by
    obtain ⟨F, l, k⟩ := bad (ω.1 ⊔ ω.2.1.sup (·.1.1.support))
    rw [sup_le_iff, Finset.sup_le_iff] at l
    push Not at k
    let f (t : Sec) : (F → ℕ) × S := (fun j => t.1.1 j, t.1.2)
    obtain ⟨D, E, regular, kills, wide, prime, k⟩ := k (ω.2.1.image f) (2 * ω.2.2 + F.sup Net.n)
      (Finset.forall_mem_image.2 fun t m => mem_sec_of_subset (l.2 t m) t.2)
    obtain ⟨Q, p⟩ := (Slice.mk F D E regular kills).exists_isPoly
    refine ⟨_, Q, p, k Q p, l.1, fun j => le_trans (Nat.add_le_add_left (F.le_sup j.2) _) (wide j), fun s ms t mt k => ?_⟩
    have := prime [f s, f t] (by simp) le_rfl (by simp [-Finset.mem_image, Finset.mem_image_of_mem, ms, mt])
    simp only [List.map, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, add_zero, mul_one, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left] at this
    exact this k
  choose Y Q poly bad sub wide prime using ex
  let U : Ultrafilter (Finset C.Net × Finset Sec × ℕ) := .of atTop
  have ge a : ∀ᶠ ω in U.toFilter, a ≤ ω := Ultrafilter.of_le _ (eventually_ge_atTop a)
  have fine : C.Fine U Y (·.2.2) :=
    { mem j := (ge ({j}, ∅, 0)).mono fun ω l => sub ω (l.1 (by simp))
      large k := (ge (∅, ∅, k)).mono fun _ l => l.2.2
      wide
      prime {d e s t} ms mt := (ge (∅, {⟨(d, s), ms⟩, ⟨(e, t), mt⟩}, 0)).mono fun ω l =>
        prime ω ⟨(d, s), ms⟩ (l.2.1 (by simp)) ⟨(e, t), mt⟩ (l.2.1 (by simp)) }
  have out g (m : g ∈ B) : g ∉ annLim U Q := fun k => let ⟨ω, k⟩ := Eventually.exists k; bad ω g m k
  have p := fine.isPoint poly fun k => out _ ne.some_mem (by simp [(Ideal.eq_top_iff_one _).2 k])
  obtain ⟨J, z, g, m, r⟩ := h p.point
  exact out g m (Counts.mem (fine.counts poly) p z r)

end SteinbergRankThree.Picard.Cox
