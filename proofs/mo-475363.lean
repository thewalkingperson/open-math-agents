import OMAStatements.S_mo_475363

open OMA.S_mo_475363
open scoped MonoidAlgebra

namespace OMA.P_mo_475363

def words : Fin 24 → List (Fin 3) := ![[], [2], [1], [1, 2], [2, 1], [1, 2, 1], [0], [0, 2], [0, 1], [0, 1, 2], [0, 2, 1], [0, 1, 2, 1], [1, 0], [1, 0, 2], [0, 1, 0], [0, 1, 0, 2], [1, 0, 2, 1], [0, 1, 0, 2, 1], [2, 1, 0], [1, 2, 1, 0], [0, 2, 1, 0], [0, 1, 2, 1, 0], [1, 0, 2, 1, 0], [0, 1, 0, 2, 1, 0]]

def gen (i : Fin 3) : Demazure := ⟨step i, Submonoid.subset_closure ⟨i, rfl⟩⟩

def w (i : Fin 24) : Demazure := ((words i).map gen).prod

def pmr : Fin 24 → ℕ := ![1331214537196502869015340298036888, 1331214539017149923733200935376665, 1331415543611541988310454324786890, 1331415545433240865554820827572619, 1331415545432189052549858112694140, 1331415545433240875081867934951869, 1333530399667451436758783588898990, 1333530401488098491476644226238767, 1333735426071208396720984262584544, 1333735427892928309685584009272225, 1333735427891855460960388050491794, 1333735427892928319212631116651475, 1333731748060697455688585185708740, 1333731749882398122429976055266117, 1333735775028562375940053210946294, 1333735776850284114922024760462775, 1333735776850263052208500551928744, 1333735776850284124449081422990825, 1333731749881344519927989023440090, 1333731749882398131957023212498267, 1333735776849209440179457048677644, 1333735776850284124449071917694925, 1333735776850263052208500601781694, 1333735776850284124449081472843775]
def pm (i j : Fin 24) : Fin 24 := ⟨pmr i / 24 ^ j.val % 24, by omega⟩

def run (i k : Fin 24) : Fin 24 := (words i).foldl stepTable k

theorem word_apply (l : List (Fin 3)) (k : Fin 24) :
    ((l.map gen).prod).val.unop k = l.foldl stepTable k := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih =>
    change ((l.map gen).prod).val.unop (stepTable k i) = l.foldl stepTable (stepTable k i)
    exact ih _

theorem w_apply (i k : Fin 24) : (w i).val.unop k = run i k := word_apply _ _

set_option maxHeartbeats 0 in
theorem run_eval : ∀ i : Fin 24, run i 0 = i := by decide +kernel

theorem w_eval (i : Fin 24) : (w i).val.unop 0 = i := by rw [w_apply, run_eval]

theorem w_inj : Function.Injective w := by
  intro i j h
  simpa only [w_eval] using congrArg (fun x : Demazure => x.val.unop 0) h

set_option maxHeartbeats 0 in
theorem run_mul_point : ∀ i j k : Fin 24, run j (run i k) = run (pm i j) k := by
  decide +kernel

theorem w_mul_point (i j k : Fin 24) : (w i * w j).val.unop k = (w (pm i j)).val.unop k := by
  change (w j).val.unop ((w i).val.unop k) = (w (pm i j)).val.unop k
  simp only [w_apply]
  exact run_mul_point i j k

theorem w_mul (i j : Fin 24) : w i * w j = w (pm i j) := by
  apply Subtype.ext
  apply MulOpposite.unop_injective
  funext k
  exact w_mul_point i j k

theorem w_one : w 0 = 1 := rfl

theorem gen_eq (i : Fin 3) : gen i = w (stepTable 0 i) := by
  fin_cases i <;> rfl

theorem w_surj : Function.Surjective w := by
  intro x
  have h : ∀ y ∈ Demazure, ∃ i, (w i).val = y := by
    intro y hy
    change y ∈ Submonoid.closure (Set.range step) at hy
    induction hy using Submonoid.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨stepTable 0 i, congrArg Subtype.val (gen_eq i).symm⟩
    | one => exact ⟨0, rfl⟩
    | mul y z hy hz iy iz =>
      obtain ⟨i, hi⟩ := iy
      obtain ⟨j, hj⟩ := iz
      exact ⟨pm i j, by rw [← w_mul]; change (w i).val * (w j).val = y * z; rw [hi, hj]⟩
  obtain ⟨a, ha⟩ := h x.val x.property
  exact ⟨a, Subtype.ext ha⟩

abbrev L := List (Fin 24 × ℤ)
abbrev I := Fin 8 ⊕ (Fin 10 ⊕ Fin 6)
def ed (n : ℕ) : Fin 24 × ℤ :=
  (⟨n / 4 % 24, by omega⟩, match n % 4 with | 0 => 1 | 1 => -1 | 2 => 2 | _ => 0)
def es : Fin 8 → L := ![[0, 5, 9, 12, 16, 21, 25, 28, 32, 37, 41, 44, 48, 53, 57, 60, 64, 69, 73, 76, 80, 85, 89, 92].map ed, [24, 29, 33, 36, 40, 45].map ed, [8, 13, 41, 44, 49, 52, 65, 68, 80, 85, 88, 93].map ed, [56, 61].map ed, [4, 17, 29, 40, 72, 81].map ed, [28, 45, 81, 86, 93].map ed, [20, 77].map ed, [92].map ed]
def ars : Fin 10 → L := ![[32, 37, 41, 44, 57, 60, 80, 85].map ed, [48, 53, 57, 60, 64, 69].map ed, [12, 21, 53, 64, 76, 89].map ed, [16, 21, 41, 44, 73, 76, 80, 85].map ed, [60, 69].map ed, [80, 85].map ed, [44, 85].map ed, [76, 89].map ed, [52, 61, 77, 84].map ed, [40, 45, 81, 84].map ed]
def ts : Fin 6 → L := ![[36, 45, 61, 68, 84, 93].map ed, [72, 77, 81, 84, 88, 93].map ed, [68, 93].map ed, [88, 93].map ed, [65, 68, 88, 93].map ed, [84, 93].map ed]
def bs : I → L
  | .inl i => es i
  | .inr (.inl i) => ars i
  | .inr (.inr i) => ts i

def ivd (n : ℕ) : I × ℤ :=
  (match n / 20 with
   | 0 => Sum.inl ⟨n / 2 % 8, by omega⟩
   | 1 => Sum.inr (Sum.inl ⟨n / 2 % 10, by omega⟩)
   | _ => Sum.inr (Sum.inr ⟨n / 2 % 10 % 6, by omega⟩), if n % 2 = 1 then 1 else -1)
def invc : Fin 24 → List ℕ := ![[1, 3, 5, 7, 9, 11, 13, 15], [9, 11, 13, 15, 27, 31], [5, 7, 13, 15, 23, 25, 29, 35, 37, 39, 49, 50], [13, 15, 25, 29, 35, 37, 47, 49, 50], [13, 15, 27, 31, 35, 39, 43], [13, 15, 35, 47], [3, 7, 11, 15, 21, 33], [11, 15, 31, 33], [7, 15, 21, 29, 33, 39, 41], [15, 29, 33, 41], [15, 31, 33, 39, 51], [15, 33, 51], [7, 15, 23, 29, 35, 37, 45, 49, 50], [15, 29, 35, 37, 45, 47, 50], [7, 15, 29, 45], [15, 29, 45], [15, 45, 47, 48], [15, 45], [15, 31, 35, 43], [15, 35, 47], [15, 31, 51], [15, 51], [15, 47], [15]]
def inv : Fin 24 → List (I × ℤ) := fun i => (invc i).map ivd

def cf (l : L) (i : Fin 24) : ℤ := (l.map fun p => if p.1 = i then p.2 else 0).sum
def times (l r : L) : L := l.flatMap fun p => r.map fun q => (pm p.1 q.1, p.2 * q.2)
def scale (n : ℤ) (l : L) : L := l.map fun p => (p.1, n * p.2)
def av (i j : Fin 10) : L :=
  match arrowProduct i j with
  | none => []
  | some (pos,k) => if pos then ts k else scale (-1) (ts k)
def unfoldInv (i : Fin 24) : L := (inv i).flatMap fun p => scale p.2 (bs p.1)

set_option maxHeartbeats 0 in
theorem cert_one : ∀ k : Fin 24, cf ((List.ofFn es).flatten) k = cf [(0,1)] k := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert_ee : ∀ i j : Fin 8, ∀ k : Fin 24, cf (times (es i) (es j)) k = cf (if i = j then es i else []) k := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem cert_ea : ∀ i : Fin 10, ∀ k : Fin 24, cf (times (es (src i)) (ars i)) k = cf (ars i) k := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert_ae : ∀ i : Fin 10, ∀ k : Fin 24, cf (times (ars i) (es (dst i))) k = cf (ars i) k := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert_tw : ∀ i : Fin 6, ∀ k : Fin 24, cf (times (ars (firstArrow i)) (ars (secondArrow i))) k = cf (ts i) k := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert_aa : ∀ i j : Fin 10, ∀ k : Fin 24, cf (times (ars i) (ars j)) k = cf (av i j) k := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert_ta : ∀ i : Fin 6, ∀ j : Fin 10, ∀ k : Fin 24, cf (times (ts i) (ars j)) k = cf [] k := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert_inv : ∀ i k : Fin 24, cf (unfoldInv i) k = cf [(i,1)] k := by decide +kernel

variable (K : Type) [Field K]
noncomputable def ev (l : L) : Hecke K := (l.map fun p => MonoidAlgebra.single (w p.1) (p.2 : K)).sum

theorem ev_cf (l : L) (i : Fin 24) : (ev K l).coeff (w i) = (cf l i : K) := by
  classical
  induction l with
  | nil => simp [ev, cf]
  | cons p l ih =>
    simp only [ev, cf, List.map_cons, List.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add] at *
    rw [ih, MonoidAlgebra.coeff_single_apply]
    by_cases h : p.1 = i
    · simp [h]
    · simp [h, w_inj.ne h]

theorem ev_eq (l r : L) (h : ∀ i, cf l i = cf r i) : ev K l = ev K r := by
  apply MonoidAlgebra.coeff_injective
  ext i
  obtain ⟨j, rfl⟩ := w_surj i
  rw [ev_cf, ev_cf, h]

@[simp] theorem ev_nil : ev K [] = 0 := rfl
@[simp] theorem ev_append (l r : L) : ev K (l ++ r) = ev K l + ev K r := by
  simp [ev]
theorem ev_scale (n : ℤ) (l : L) : ev K (scale n l) = (n : K) • ev K l := by
  induction l with
  | nil => simp [scale]
  | cons p l ih =>
    simp only [scale, ev, List.map_cons, List.sum_cons, Int.cast_mul, smul_add, MonoidAlgebra.smul_single, smul_eq_mul] at *
    rw [ih]

theorem ev_times (l r : L) : ev K (times l r) = ev K l * ev K r := by
  induction l with
  | nil => simp [times, ev]
  | cons p l ih =>
    change ev K ((r.map fun q => (pm p.1 q.1, p.2 * q.2)) ++ times l r) =
      (MonoidAlgebra.single (w p.1) (p.2 : K) + ev K l) * ev K r
    rw [ev_append, ih, add_mul]
    congr 1
    clear ih
    induction r with
    | nil => simp
    | cons q r ihr =>
      change MonoidAlgebra.single (w (pm p.1 q.1)) ((p.2 * q.2 : ℤ) : K) +
        ev K (r.map fun q => (pm p.1 q.1, p.2 * q.2)) =
        MonoidAlgebra.single (w p.1) (p.2 : K) *
          (MonoidAlgebra.single (w q.1) (q.2 : K) + ev K r)
      rw [ihr, mul_add, MonoidAlgebra.single_mul_single, w_mul, Int.cast_mul]

theorem ev_flatten (ls : List L) : ev K ls.flatten = (ls.map (ev K)).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [ih]

theorem inv_span (l : List (I × ℤ)) :
    ev K (l.flatMap fun p => scale p.2 (bs p.1)) ∈ Submodule.span K (Set.range fun i : I => ev K (bs i)) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.flatMap_cons, ev_append, ev_scale]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1, rfl⟩)) ih

theorem hs : ⊤ ≤ Submodule.span K (Set.range fun i : I => ev K (bs i)) := by
  let base := (MonoidAlgebra.basis Demazure K).reindex (Equiv.ofBijective w ⟨w_inj,w_surj⟩).symm
  rw [← base.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have h := ev_eq K (unfoldInv i) [(i,1)] (cert_inv i)
  have hm := inv_span K (inv i)
  change ev K (unfoldInv i) ∈ _ at hm
  rw [h] at hm
  simp only [base, Module.Basis.reindex_apply, Equiv.symm_symm, MonoidAlgebra.basis_apply]
  change MonoidAlgebra.single (w i) 1 ∈ _
  simpa [ev] using hm

end OMA.P_mo_475363

open OMA.P_mo_475363

theorem OMA.solution : type_of% @OMA.S_mo_475363.main := by
  intro K _
  classical
  let base := (MonoidAlgebra.basis Demazure K).reindex (Equiv.ofBijective w ⟨w_inj,w_surj⟩).symm
  have hc : Fintype.card I = Module.finrank K (Hecke K) := by
    rw [Module.finrank_eq_card_basis base]
    decide
  let b := basisOfTopLeSpanOfCardEqFinrank (fun i : I => ev K (bs i)) (hs K) hc
  have hb : ∀ i, b i = ev K (bs i) := by
    intro i
    simp [b]
  have ht : ∀ i, twoStep (fun j => ev K (ars j)) i = ev K (ts i) := by
    intro i
    rw [twoStep, ← ev_times]
    exact ev_eq K _ _ (cert_tw i)
  have hta : ∀ i j, ev K (ts i) * ev K (ars j) = 0 := by
    intro i j
    rw [← ev_times, ← ev_nil K]
    exact ev_eq K _ _ (cert_ta i j)
  have hav : ∀ i j, arrowValue (fun k => ev K (ars k)) i j = ev K (av i j) := by
    intro i j
    cases h : arrowProduct i j with
    | none => simp [arrowValue, av, h]
    | some p =>
      obtain ⟨pos,k⟩ := p
      cases pos <;> simp [arrowValue, av, h, ht, ev_scale, neg_smul]
  have haa : ∀ i j, ev K (ars i) * ev K (ars j) = ev K (av i j) := by
    intro i j
    rw [← ev_times]
    exact ev_eq K _ _ (cert_aa i j)
  refine ⟨fun i => ev K (es i), fun i => ev K (ars i), b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact hb _
  · intro i; exact hb _
  · intro i; rw [hb, ht]; rfl
  · have h := ev_eq K (List.ofFn es).flatten [(0,1)] cert_one
    rw [ev_flatten, List.map_ofFn, List.sum_ofFn] at h
    simpa [ev, w_one, MonoidAlgebra.one_def] using h
  · intro i j
    rw [← ev_times]
    have h := ev_eq K _ _ (cert_ee i j)
    split <;> simp_all
  · intro i
    have h := ev_eq K _ _ (cert_ea i)
    have h' := ev_eq K _ _ (cert_ae i)
    rw [ev_times] at h h'
    rw [h, h']
  · intro i j; rw [haa, hav]
  · intro i j k
    rw [haa]
    cases h : arrowProduct i j with
    | none => simp [av, h]
    | some p =>
      obtain ⟨pos,t⟩ := p
      cases pos <;> simp [av, h, ev_scale, neg_smul, hta]
