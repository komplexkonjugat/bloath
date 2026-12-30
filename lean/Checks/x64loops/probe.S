/* Keep the pointer, length and signed accumulator at full SysV width.
   The caller's stack word and all six nonvolatile registers must survive. */
.text
.globl invoke
.type invoke,@function
invoke:
    push %rbp
    push %rbx
    push %r12
    push %r13
    push %r14
    push %r15
    push %rsp
    mov %rdi, %rax
    mov %rsi, %rdi
    mov %rdx, %rsi
    mov %rcx, %rdx
    mov $-11, %rbp
    mov $-22, %rbx
    mov $-33, %r12
    mov $-44, %r13
    mov $-55, %r14
    mov $-66, %r15
    call *%rax
    lea 8(%rsp), %rcx
    cmp %rcx, (%rsp)
    jne .Lbad
    cmp $-11, %rbp
    jne .Lbad
    cmp $-22, %rbx
    jne .Lbad
    cmp $-33, %r12
    jne .Lbad
    cmp $-44, %r13
    jne .Lbad
    cmp $-55, %r14
    jne .Lbad
    cmp $-66, %r15
    jne .Lbad
    add $8, %rsp
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbx
    pop %rbp
    ret
.Lbad:
    ud2
.size invoke,.-invoke
.section .note.GNU-stack,"",@progbits
